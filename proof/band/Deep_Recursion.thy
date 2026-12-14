section \<open>Charging the deep split to its frontier\<close>
theory Deep_Recursion
  imports Deep_Layout
begin

lemma deep_price_expansion:
  fixes L y e :: real
  assumes "0 < L"
  shows "reconstruction_price L y e =
    y * (log 2 y + log 2 e / 8 + log 2 y * log 2 e / (96 * L))"
  using assms unfolding reconstruction_price_def Phi_def by (simp add: field_simps; algebra)

lemma deep_price_drop:
  fixes L M R d :: real and mass diam :: "'a \<Rightarrow> real"
  assumes L: "0 < L" and root: "1 \<le> R" "R \<le> M" "1 \<le> d" "log 2 d \<le> 3 * L"
    and leaf: "\<And>i. i \<in> set ls \<Longrightarrow> 1 \<le> mass i \<and> mass i \<le> R \<and>
      log 2 (mass i) \<le> L \<and> 1 \<le> diam i \<and> diam i \<le> d"
    and cover: "R \<le> sum_list (map mass ls)"
  shows "reconstruction_price L R d - (\<Sum>i\<leftarrow>ls. reconstruction_price L (mass i) (diam i))
    \<le> (13/12) * (\<Sum>i\<leftarrow>ls. size_diameter_credit M d (mass i) (diam i))"
proof -
  let ?f = "\<lambda>y e. log 2 y + log 2 e / 8 + log 2 y * log 2 e / (96 * L)"
  have nn: "0 \<le> ?f R d"
    using root L by (intro add_nonneg_nonneg divide_nonneg_nonneg mult_nonneg_nonneg) simp_all
  have upper: "log 2 d / (96 * L) \<le> 1/32" using L root(4) by (simp add: divide_le_eq)
  have each: "mass i * ?f R d - reconstruction_price L (mass i) (diam i)
      \<le> (13/12) * size_diameter_credit M d (mass i) (diam i)"
    if i: "i \<in> set ls" for i
  proof -
    let ?y = "mass i" and ?e = "diam i"
    let ?a = "log 2 R - log 2 ?y" and ?b = "log 2 d - log 2 ?e"
    have data: "1 \<le> ?y" "?y \<le> R" "log 2 ?y \<le> L" "1 \<le> ?e" "?e \<le> d"
      using leaf[OF i] by auto
    have ng: "0 \<le> ?a" "0 \<le> ?b" using data by simp_all
    have ym: "log 2 R \<le> log 2 M" using root by simp
    have uy: "log 2 ?y / (96 * L) \<le> 1/96" using data L by (simp add: divide_le_eq)
    have id: "?f R d - ?f ?y ?e =
      ?a * (1+log 2 d / (96 * L)) + ?b * (1/8+log 2 ?y / (96 * L))"
      using L by (simp add: field_simps; algebra)
    have a: "?a * (1+log 2 d / (96 * L)) \<le> ?a * (1+1/32)"
      by (rule mult_left_mono[OF _ ng(1)]) (use upper in linarith)
    have b: "?b * (1/8+log 2 ?y / (96 * L)) \<le> ?b * (1/8+1/96)"
      by (rule mult_left_mono[OF _ ng(2)]) (use uy in linarith)
    have a': "?a * (1+1/32) \<le> (13/12) * (log 2 M-log 2 ?y)"
    proof -
      have diff: "?a \<le> log 2 M-log 2 ?y" using ym by linarith
      have "?a * (1+1/32) \<le> ?a * (13/12)" by (rule mult_left_mono[OF _ ng(1)]) simp
      also have "\<dots> \<le> (log 2 M-log 2 ?y) * (13/12)"
        by (rule mult_right_mono[OF diff]) simp
      finally show ?thesis by (simp only: mult.commute[of _ "13/12"])
    qed
    have b': "?b * (1/8+1/96) = (13/12) * (?b/8)" by (simp add: field_simps)
    have "?f R d - ?f ?y ?e \<le> ?a * (1+1/32) + ?b * (1/8+1/96)"
      unfolding id by (rule add_mono[OF a b])
    also have "\<dots> \<le> (13/12) * (log 2 M-log 2 ?y) + ?b * (1/8+1/96)"
      by (rule add_right_mono[OF a'])
    also have "\<dots> = (13/12) * ((log 2 M-log 2 ?y)+?b/8)"
      unfolding b' by (rule distrib_left[symmetric])
    finally have "?y * (?f R d - ?f ?y ?e)
        \<le> ?y * ((13/12) * ((log 2 M-log 2 ?y)+?b/8))"
      by (rule mult_left_mono) (use data in simp)
    then show ?thesis
      by (simp add: deep_price_expansion[OF L] size_diameter_credit_def algebra_simps)
  qed
  have rd: "R * ?f R d \<le> sum_list (map mass ls) * ?f R d" by (rule mult_right_mono[OF cover nn])
  have sums: "(\<Sum>i\<leftarrow>ls. mass i * ?f R d - reconstruction_price L (mass i) (diam i))
      \<le> (\<Sum>i\<leftarrow>ls. (13/12) * size_diameter_credit M d (mass i) (diam i))"
    by (rule sum_list_mono[OF each])
  have "R * ?f R d - (\<Sum>i\<leftarrow>ls. reconstruction_price L (mass i) (diam i))
      \<le> sum_list (map mass ls) * ?f R d - (\<Sum>i\<leftarrow>ls. reconstruction_price L (mass i) (diam i))"
    unfolding diff_conv_add_uminus by (rule add_right_mono[OF rd])
  also have "\<dots> = (\<Sum>i\<leftarrow>ls. mass i * ?f R d - reconstruction_price L (mass i) (diam i))"
    by (simp only: sum_list_subtractf sum_list_mult_const)
  also note sums
  finally show ?thesis unfolding deep_price_expansion[OF L, of R d] by (simp only: sum_list_const_mult)
qed

text \<open>
  Collapse each maximal small subtree to a leaf whose work is the complete
  bill of the ordinary band solver on that subtree. Charge O(L) per unit of
  leaf mass and sum those charges using conservation of the product potential.
  Since b * tau is at most L, the aggregate fits the correction budget.
  The construction and merges use the reconstruction credits.
\<close>

theorem deep_scale_budget:
  fixes L b tau A B :: real and mass diam work :: "'v call \<Rightarrow> real"
  assumes params: "1 \<le> L" "0 < b" "0 < tau" "b * tau \<le> L" "0 \<le> A" "0 \<le> B"
    and sizes: "\<And>s. s \<in> subtrees tree \<Longrightarrow> 1 \<le> mass s \<and> log 2 (mass s) \<le> L \<and>
      1 \<le> diam s \<and> log 2 (diam s) \<le> 3 * L"
    and smaller: "\<And>s i. s \<in> subtrees tree \<Longrightarrow> i \<in> set (children s) \<Longrightarrow>
      mass i \<le> mass s \<and> diam i \<le> diam s"
    and cover: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      mass s \<le> sum_list (map mass (children s))"
    and conserve: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      (\<Sum>i\<leftarrow>children s. Phi L (mass i) (diam i)) \<le> Phi L (mass s) (diam s)"
    and leaf: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s=[] \<Longrightarrow> work s \<le> B * L * mass s"
    and split: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      work s \<le> A * L/(b * tau) * (\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i))"
  shows "tsum work tree \<le> 3 * (A+B) * mass tree * L^2/(b * tau)"
proof -
  let ?K = "A/(b * tau)"
  let ?I = "\<lambda>s. if children s = [] then 0 else work s"
  let ?J = "\<lambda>s. if children s = [] then work s else 0"
  let ?V = "mass tree"
  let ?g = "\<lambda>s. Phi L (mass s) (diam s)"
  let ?rate = "B * L"
  have K: "0 \<le> ?K" using params by simp
  have spl: "?I s \<le> ?K * L * (\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i))"
    if "s \<in> subtrees tree" "children s \<noteq> []" for s
    using split[OF that] that(2) by (simp add: divide_inverse mult_ac)
  have "tsum ?I tree \<le> 3 * ?K * ?V * L^2"
  proof (rule product_tree_budget[where L=L and K="?K" and mass=mass and diam=diam, OF params(1) K])
    fix s assume at: "s \<in> subtrees tree"
    show "1 \<le> mass s \<and> log 2 (mass s) \<le> L \<and> 1 \<le> diam s \<and> log 2 (diam s) \<le> 3 * L"
      by (rule sizes[OF at])
  next
    fix s i assume at: "s \<in> subtrees tree" "i \<in> set (children s)"
    show "mass i \<le> mass s \<and> diam i \<le> diam s" by (rule smaller[OF at])
  next
    fix s assume at: "s \<in> subtrees tree" "children s \<noteq> []"
    show "mass s \<le> sum_list (map mass (children s))" by (rule cover[OF at])
  next
    fix s assume at: "s \<in> subtrees tree" "children s \<noteq> []"
    show "(\<Sum>i\<leftarrow>children s. Phi L (mass i) (diam i)) \<le> Phi L (mass s) (diam s)" by (rule conserve[OF at])
  next
    fix s assume at: "s \<in> subtrees tree" "children s = []"
    show "?I s \<le> ?K * L * mass s" using at(2) K params sizes[OF at(1)] by simp
  next
    fix s assume at: "s \<in> subtrees tree" "children s \<noteq> []"
    show "?I s \<le> ?K * L * (\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i))"
      by (rule spl[OF at])
  qed
  then have internal: "tsum ?I tree \<le> 3 * A * ?V * L^2/(b * tau)" by (simp add: divide_inverse mult_ac)
  have L: "0 < L" and rate: "0 \<le> ?rate" using params by simp_all
  have v: "1 \<le> ?V" using sizes[OF subtrees_self] by simp
  have density: "density L ?V (diam tree) \<le> 143/128"
    by (rule density_bounds(2)[OF L]) (use sizes[OF subtrees_self] in auto)
  have root: "?g tree \<le> (143/128) * ?V"
    using mult_right_mono[OF density, of ?V] v
    by (simp only: density_def Phi_def mult_ac; simp)
  have local: "?J s + (\<Sum>i\<leftarrow>children s. ?rate * ?g i) \<le> ?rate * ?g s"
    if s: "s \<in> subtrees tree" for s
  proof (cases "children s = []")
    case True
    have "mass s \<le> ?g s" by (rule Phi_ge[OF L]) (use sizes[OF s] in auto)
    from mult_left_mono[OF this rate] leaf[OF s True] show ?thesis using True by simp
  next
    case False
    show ?thesis using mult_left_mono[OF conserve[OF s False] rate] False by (simp add: sum_list_const_mult)
  qed
  have leaves: "tsum ?J tree \<le> ?rate * ((143/128) * ?V) * 1^2"
  proof (rule staged_scale_work[where L=1 and rate="?rate" and potential="?g"])
    fix s assume "s \<in> subtrees tree"
    then show "?J s + (\<Sum>i\<leftarrow>children s. ?rate * ?g i) \<le> ?rate * ?g s" by (rule local)
  next
    show "?g tree \<le> (143/128) * ?V * 1" using root by simp
    show "?rate = ?rate * 1" by simp
    show "0 \<le> ?rate" by (rule rate)
  qed
  have nonneg: "0 \<le> B * L * ?V" using params v by simp
  have "tsum ?J tree \<le> (143/128) * (B * L * ?V)" using leaves by (simp add: mult_ac)
  also have "\<dots> \<le> 3 * (B * L * ?V)" by (rule mult_right_mono[OF _ nonneg]) simp
  also have "\<dots> \<le> 3 * B * ?V * L^2/(b * tau)"
  proof -
    have den: "0 < b * tau" using params by simp
    have "3 * (B * L * ?V) * (b * tau) \<le> 3 * (B * L * ?V) * L"
      by (rule mult_left_mono[OF params(4)]) (use nonneg in simp)
    then show ?thesis by (simp only: pos_le_divide_eq[OF den] power2_eq_square mult_ac)
  qed
  finally have leaf_bound: "tsum ?J tree \<le> 3 * B * ?V * L^2/(b * tau)" .
  have sum: "work = (\<lambda>s. ?I s + ?J s)" by auto
  have "tsum work tree = tsum ?I tree + tsum ?J tree" by (subst sum) (rule tsum_add)
  also have "\<dots> \<le> 3 * A * ?V * L^2/(b * tau) + 3 * B * ?V * L^2/(b * tau)"
    by (rule add_mono[OF internal leaf_bound])
  also have "\<dots> = 3 * (A+B) * ?V * L^2/(b * tau)"
    by (simp only: add_divide_distrib[symmetric]; rule arg_cong[where f="\<lambda>z. z/(b * tau)"]; algebra)
  finally show ?thesis .
qed

lemma small_subtree_price:
  fixes L b m d :: real
  assumes L: "0 < L" and b: "1 \<le> b" and m: "1 \<le> m" "log 2 m \<le> 4*b" "log 2 m \<le> L"
    and d: "1 \<le> d" "d \<le> 4* m" "log 2 d \<le> 3*L"
  shows "(143/128)*reconstruction_price L m d + Phi L m d \<le> 7*b* m"
proof -
  have four: "log 2 (4::real) = 2" by (simp add: log_nat_power[of 2 2 2, simplified] numeral_eq_Suc)
  have "log 2 d \<le> log 2 (4* m)" using m d by simp
  also have "\<dots> = 2+log 2 m" using m four by (simp add: log_mult)
  also have "\<dots> \<le> 6*b" using m(2) b by linarith
  finally have ld: "log 2 d \<le> 6*b" .
  have "log 2 m * log 2 d \<le> L*log 2 d" by (rule mult_right_mono[OF m(3)]) (use d in simp)
  then have "log 2 m*log 2 d/(96*L) \<le> (L*log 2 d)/(96*L)" by (rule divide_right_mono) (use L in simp)
  also have "\<dots> = log 2 d/96" using L by (simp add: mult.commute)
  finally have cross: "log 2 m*log 2 d/(96*L) \<le> log 2 d/96" .
  have x: "log 2 m + log 2 d/8 + log 2 m*log 2 d/(96*L) \<le> 5*b"
    using cross ld m(2) b by linarith
  have price: "reconstruction_price L m d \<le> 5*b* m"
    using mult_left_mono[OF x, of m] m(1) by (simp only: deep_price_expansion[OF L] mult.commute; simp)
  have rho: "density L m d \<le> 143/128" using density_bounds(2)[OF L m(1,3) d(1,3)] .
  have phi: "Phi L m d \<le> (143/128)* m"
    using mult_right_mono[OF rho, of m] m(1) by (simp only: Phi_def density_def mult_ac; simp)
  have "(143/128)*reconstruction_price L m d + Phi L m d \<le> (143/128)*(5*b* m)+(143/128)* m"
    by (intro add_mono mult_left_mono price phi) simp
  also have "\<dots> \<le> 7*b* m" using mult_right_mono[OF b, of m] m(1) by (simp add: algebra_simps; linarith)
  finally show ?thesis .
qed

subsection \<open>Using the deep split in the potential recursion\<close>

datatype deep_shape =
    Deep_Heavy band_node
  | Deep_Frontier band_node "merge_layer list" band_node "merge_layer list"

fun deep_requests where
  "deep_requests (Deep_Heavy node) = node_kids node"
| "deep_requests (Deep_Frontier residual more wide ls) =
     node_kids residual @ filter (\<lambda>K. fst K \<noteq> node_domain residual) (node_kids wide)"

fun deep_shape_ok where
  "deep_shape_ok E c P d (Deep_Heavy node) =
    (node_domain node = P \<and> band_lawful E c d node)"
| "deep_shape_ok E c P d (Deep_Frontier residual more wide ls) =
    (node_domain wide = P \<and> node_domain residual \<subseteq> P \<and>
      band_lawful E c d residual \<and> band_lawful E c d wide \<and>
      layers_ok E c d (node_kids wide) (band_union (node_outer wide)) ls \<and>
      layers_ok E c d (node_kids residual) (band_union (node_outer residual)) more)"

fun execute_deep_shape where
  "execute_deep_shape order join solve (Deep_Heavy node) = execute_band order join solve node"
| "execute_deep_shape order join solve (Deep_Frontier residual more wide ls) = execute_deep order join solve residual more wide ls"

context signed_rows
begin

lemma deep_shape_answer:
  assumes ok: "deep_shape_ok E c P d shape"
    and P: "P \<subseteq> {..<N}" "finite P" "call_inv E c P d" and d: "1 \<le> d"
    and order: "\<And>A. A \<subseteq> P \<Longrightarrow> distinct (order A) \<and> set (order A) = A"
    and kids: "\<And>K e. (K,e) \<in> set (deep_requests shape) \<Longrightarrow> region_answer E c K (order K) (solve K e)"
  shows "region_answer E c P (order P) (execute_deep_shape order combine solve shape)"
proof (cases shape)
  case (Deep_Heavy node)
  have node: "node_domain node = P" "band_lawful E c d node" using ok by (simp_all add: Deep_Heavy)
  have run: "region_answer E c (node_domain node) (order (node_domain node)) (execute_band order combine solve node)"
    by (rule execute_band_correct[OF node(2) _ P d order]) (use node(1) kids in \<open>auto simp: Deep_Heavy\<close>)
  then show ?thesis by (simp add: Deep_Heavy node(1))
next
  case (Deep_Frontier residual more wide ls)
  have node: "node_domain wide = P" "node_domain residual \<subseteq> P"
      "band_lawful E c d residual" "band_lawful E c d wide"
      "layers_ok E c d (node_kids wide) (band_union (node_outer wide)) ls"
      "layers_ok E c d (node_kids residual) (band_union (node_outer residual)) more"
    using ok by (simp_all add: Deep_Frontier)
  have run: "region_answer E c (node_domain wide) (order (node_domain wide)) (execute_deep order combine solve residual more wide ls)"
    by (rule execute_deep_correct[OF node(3,4,5,6,2) _ P d order]) (use node(1) kids in \<open>auto simp: Deep_Frontier\<close>)
  then show ?thesis by (simp add: Deep_Frontier node(1))
qed

end

primrec deep_regions where
  "deep_regions order trial enabled fallback layout join 0 = (\<lambda>X d. NegCycle)"
| "deep_regions order trial enabled fallback layout join (Suc k) = (\<lambda>X incoming.
    let vs = order X; d = min incoming (4*length vs) in
    if vs = [] then Return []
    else if \<not> enabled X then fallback (Suc k) X incoming
    else case trial vs of potential_ops.GNeg \<Rightarrow> NegCycle
      | potential_ops.GDone ys \<Rightarrow> Return ys
      | potential_ops.GMore \<Rightarrow>
         (if length vs \<le> 16 \<or> d < 2 then NegCycle
          else execute_deep_shape order join (deep_regions order trial enabled fallback layout join k) (layout X d)))"

locale deep_region_solver = band_region_solver +
  fixes enabled :: "nat set \<Rightarrow> bool"
    and deep_layout :: "nat set \<Rightarrow> nat \<Rightarrow> deep_shape"
  assumes deep_layout:
   "\<And>X d. X \<subseteq> V \<Longrightarrow> X \<noteq> {} \<Longrightarrow> call_inv E c X d \<Longrightarrow>
      2 \<le> d \<Longrightarrow> d \<le> 4*card X \<Longrightarrow> enabled X \<Longrightarrow>
      deep_shape_ok E c X d (deep_layout X d) \<and>
       (\<forall>(B,e)\<in>set (deep_requests (deep_layout X d)).
          call_inv E c B e \<and> B \<subseteq> X \<and> 1 \<le> e \<and> R.vol B + e < R.vol X + d)"
begin

abbreviation "run_deep \<equiv> deep_regions order_of (trial_region N st0 to0 eid0 cst)
   enabled run_bands deep_layout rows.combine"

theorem deep_region_answer:
  assumes X: "X \<subseteq> V" and d: "1 \<le> incoming" "call_inv E c X incoming"
    and fuel: "R.vol X + incoming < k"
  shows "region_answer E c X (order_of X) (run_deep k X incoming)"
using assms
proof (induction k arbitrary: X incoming)
  case 0
  then show ?case by simp
next
  case (Suc k)
  let ?vs = "order_of X" and ?d = "min incoming (4*card X)"
  have finite: "finite X" by (rule R.finite_sub[OF Suc.prems(1)])
  have order: "distinct ?vs" "set ?vs = X" "length ?vs = card X" using finite by simp_all
  show ?case
  proof (cases "X = {}")
    case True
    then show ?thesis by (simp add: region_answer_def valid_region_def)
  next
    case ne: False
    have vs: "?vs \<noteq> []" "set ?vs \<subseteq> {..<N}" using order(2) ne Suc.prems(1) indices by auto
    show ?thesis
    proof (cases "enabled X")
      case False
      then show ?thesis using vs(1) band_region_answer[OF Suc.prems] by (simp add: Let_def)
    next
      case en: True
      have d: "1 \<le> ?d" using finite ne Suc.prems(2) by (simp add: Suc_le_eq card_gt_0_iff)
      have inv: "call_inv E c X ?d" using Suc.prems(3) unfolding call_inv_def min_def by auto
      have vi: "call_inv E c (set ?vs) incoming" using Suc.prems(3) by (simp only: order)
      let ?trial = "trial_region N st0 to0 eid0 cst ?vs"
      note init = P.trial_region_correct[OF order(1) vs(2,1) Suc.prems(2) vi]
      show ?thesis
      proof (cases ?trial)
        case GNeg
        then show ?thesis using init vs en by (simp add: Let_def region_answer_def)
      next
        case (GDone ys)
        then show ?thesis using init vs order en by (simp add: Let_def region_answer_def)
      next
        case more: GMore
        show ?thesis
        proof (cases "card X \<le> 16 \<or> ?d < 2")
          case True
          then show ?thesis using init vs order more en by (auto simp: Let_def region_answer_def)
        next
          case big: False
          have two: "2 \<le> ?d" using big by arith
          let ?layout = "deep_layout X ?d"
          note sh = deep_layout[OF Suc.prems(1) ne inv two min.cobounded2 en]
          have root: "X \<subseteq> {..<N}" using Suc.prems(1) indices by blast
          have enum: "distinct (order_of A) \<and> set (order_of A) = A" if "A \<subseteq> X" for A
            using finite_subset[OF that finite] by simp
          have kids: "region_answer E c B (order_of B) (run_deep k B e)"
            if "(B,e) \<in> set (deep_requests ?layout)" for B e
          proof -
            have b: "call_inv E c B e" "B \<subseteq> X" "1 \<le> e" "R.vol B + e < R.vol X + ?d"
              using sh that by auto
            have room: "R.vol B + e < k" using b(4) Suc.prems(4) by linarith
            have Bv: "B \<subseteq> V" by (rule subset_trans[OF b(2) Suc.prems(1)])
            show ?thesis by (rule Suc.IH[OF Bv b(3,1) room])
          qed
          from rows.deep_shape_answer[OF conjunct1[OF sh] root finite inv d enum kids]
          show ?thesis using big vs order more en by (simp add: Let_def)
        qed
      qed
    qed
  qed
qed

end

end
