section \<open>Charging the deep split to its frontier\<close>
theory Deep_Budget
  imports Deep_Layout "Mikan_Band.Band_Bill"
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

lemma deep_frontier_credit:
  fixes M R d :: real and mass diam :: "'a \<Rightarrow> real"
  assumes small: "\<And>i. i \<in> set ls \<Longrightarrow> 2^tau * mass i \<le> M"
    and bounds: "\<And>i. i \<in> set ls \<Longrightarrow> (mass i = 0 \<or> 1 \<le> mass i) \<and> 1 \<le> diam i \<and> diam i \<le> d"
    and cover: "R \<le> sum_list (map mass ls)"
  shows "real tau * R \<le> (\<Sum>i\<leftarrow>ls. size_diameter_credit M d (mass i) (diam i))"
proof -
  have "real tau * R \<le> real tau * sum_list (map mass ls)" by (rule mult_left_mono[OF cover]) simp
  also have "\<dots> = (\<Sum>i\<leftarrow>ls. real tau * mass i)"
    by (induction ls) (simp_all add: algebra_simps)
  also have "\<dots> \<le> (\<Sum>i\<leftarrow>ls. size_diameter_credit M d (mass i) (diam i))"
    by (rule sum_list_mono; rule stage_credit) (use bounds small in auto)
  finally show ?thesis .
qed

fun call_frontier :: "'v call \<Rightarrow> 'v call list" where
  "call_frontier (Call P d cs) =
    (if cs = [] then [Call P d cs] else concat (map call_frontier cs))"

lemma frontier_telescope:
  fixes pay price :: "'v call \<Rightarrow> real"
  assumes local: "\<And>s. s \<in> subtrees tree \<Longrightarrow>
      pay s + (\<Sum>i\<leftarrow>children s. price i) \<le> price s"
    and leaf: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s = [] \<Longrightarrow> pay s = 0"
  shows "tsum pay tree + (\<Sum>i\<leftarrow>call_frontier tree. price i) \<le> price tree"
proof -
  have bound: "tsum pay t + (\<Sum>i\<leftarrow>call_frontier t. price i) \<le> price t"
    if "subtrees t \<subseteq> subtrees tree" for t
    using that
  proof (induction t)
    case (Call P d cs)
    let ?s = "Call P d cs"
    have at: "?s \<in> subtrees tree" using Call.prems subtrees_self by blast
    show ?case
    proof (cases "cs = []")
      case True
      then show ?thesis using leaf[OF at] by (simp add: tsum.simps)
    next
      case False
      have each: "tsum pay i + (\<Sum>j\<leftarrow>call_frontier i. price j) \<le> price i"
        if "i \<in> set cs" for i
      proof (rule Call.IH[OF that])
        have "subtrees i \<subseteq> subtrees ?s" by (rule subtrees_child) (use that in simp)
        then show "subtrees i \<subseteq> subtrees tree" using Call.prems by blast
      qed
      have flat: "(\<Sum>i\<leftarrow>concat (map call_frontier ks). price i) =
          (\<Sum>i\<leftarrow>ks. \<Sum>j\<leftarrow>call_frontier i. price j)" for ks
        by (induction ks) simp_all
      have "(tsum pay ?s) + (\<Sum>i\<leftarrow>call_frontier ?s. price i) =
          pay ?s + (\<Sum>i\<leftarrow>cs. tsum pay i + (\<Sum>j\<leftarrow>call_frontier i. price j))"
        by (simp add: tsum.simps False flat sum_list_addf add.assoc)
      also have "\<dots> \<le> pay ?s + (\<Sum>i\<leftarrow>cs. price i)"
        by (rule add_left_mono[OF sum_list_mono[OF each]])
      also have "\<dots> \<le> price ?s" using local[OF at] by simp
      finally show ?thesis .
    qed
  qed
  show ?thesis by (rule bound[OF subset_refl])
qed

lemma deep_residual_charges:
  fixes L M d :: real and mass diam credits :: "'v call \<Rightarrow> real"
  assumes L: "0 < L" and root: "1 \<le> mass tree" "mass tree \<le> M" "1 \<le> d" "log 2 d \<le> 3 * L"
    and actual: "diam tree = d"
    and leaves: "\<And>i. i \<in> set (call_frontier tree) \<Longrightarrow>
      1 \<le> mass i \<and> mass i \<le> mass tree \<and> log 2 (mass i) \<le> L \<and> 1 \<le> diam i \<and> diam i \<le> d"
    and cover: "mass tree \<le> sum_list (map mass (call_frontier tree))"
    and local: "\<And>s. s \<in> subtrees tree \<Longrightarrow>
      credits s \<le> (143/128) * (reconstruction_price L (mass s) (diam s) -
         (\<Sum>i\<leftarrow>children s. reconstruction_price L (mass i) (diam i)))"
    and terminal: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s = [] \<Longrightarrow> credits s = 0"
  defines "C \<equiv> (\<Sum>i\<leftarrow>call_frontier tree. size_diameter_credit M d (mass i) (diam i))"
  shows "tsum credits tree \<le> (5/4) * C"
proof -
  let ?f = "\<lambda>s. reconstruction_price L (mass s) (diam s)"
  have local': "credits s + (\<Sum>i\<leftarrow>children s. (143/128) * ?f i) \<le> (143/128) * ?f s"
    if "s \<in> subtrees tree" for s
    using local[OF that] by (simp only: sum_list_const_mult right_diff_distrib; linarith)
  have paid: "tsum credits tree + (\<Sum>i\<leftarrow>call_frontier tree. (143/128) * ?f i) \<le> (143/128) * ?f tree"
  proof (rule frontier_telescope)
    fix s assume "s \<in> subtrees tree"
    then show "credits s + (\<Sum>i\<leftarrow>children s. (143/128) * ?f i) \<le> (143/128) * ?f s"
      by (rule local')
  next
    fix s assume "s \<in> subtrees tree" "children s = []"
    then show "credits s = 0" by (rule terminal)
  qed
  have total: "tsum credits tree \<le> (143/128) * (?f tree -
      (\<Sum>i\<leftarrow>call_frontier tree. ?f i))"
    using paid by (simp only: sum_list_const_mult right_diff_distrib; linarith)
  have cap: "?f tree - (\<Sum>i\<leftarrow>call_frontier tree. ?f i) \<le> (13/12) * C"
    using deep_price_drop[OF L root leaves cover] unfolding actual C_def .
  have each: "0 \<le> size_diameter_credit M d (mass i) (diam i)" if i: "i \<in> set (call_frontier tree)" for i
  proof -
    have "log 2 (mass i) \<le> log 2 M" using leaves[OF i] root by (subst log_le_cancel_iff) auto
    moreover have "log 2 (diam i) \<le> log 2 d" using leaves[OF i] root by (subst log_le_cancel_iff) auto
    ultimately show ?thesis unfolding size_diameter_credit_def using leaves[OF i]
      by (intro mult_nonneg_nonneg add_nonneg_nonneg divide_nonneg_nonneg) auto
  qed
  have nonneg: "0 \<le> C" unfolding C_def by (rule sum_list_nonneg) (use each in auto)
  have "tsum credits tree \<le> (143/128) * ((13/12) * C)"
    by (rule order_trans[OF total mult_left_mono[OF cap]]) simp
  also have "\<dots> \<le> (5/4) * C"
    by (simp only: mult.assoc[symmetric]; rule mult_right_mono) (use nonneg in simp_all)
  finally show ?thesis .
qed

text \<open>
  A construction budget counts all attempts, including the terminal one.
  The second term counts reading the stored lists and testing their blocks.
\<close>

lemma deep_search_budget:
  fixes M L b tau a g q :: real
  assumes pos: "0 < b" "0 < tau" and nn: "0 \<le> a" "0 \<le> M" "0 \<le> L"
    and divs: "b * tau * (a * tau * g * q) \<le> 16 * L"
    and scans: "a^2 * b * tau \<le> M" "a^2 * b * tau \<le> L"
  shows "a * tau * M * g * q + a^2 * (M+L) \<le> 18 * M * L/(b * tau)"
proof -
  have "M * (b * tau * (a * tau * g * q)) \<le> M * (16 * L)"
    by (rule mult_left_mono[OF divs nn(2)])
  moreover have "M * (a^2 * b * tau) \<le> M * L" by (rule mult_left_mono[OF scans(2) nn(2)])
  moreover have "L * (a^2 * b * tau) \<le> L * M" by (rule mult_left_mono[OF scans(1) nn(3)])
  ultimately have "(a * tau * M * g * q+a^2 * (M+L)) * (b * tau) \<le> 18 * M * L"
    by (simp only: algebra_simps; linarith)
  then show ?thesis using pos by (simp add: le_divide_eq)
qed

lemma deep_merge_budget:
  fixes L N J G tau b M R Pr Xr Pw Xw Cr Cw :: real
  assumes positive: "0 < L" "0 < b" "0 < tau" and nonneg: "0 \<le> Cr" "0 \<le> Cw" "0 \<le> N" "0 \<le> J"
    and G: "1 \<le> G"
    and residual: "tau * R \<le> Cr" "Pr \<le> G * Cr/(4 * L)" "Xr \<le> Cr/(9 * L)"
    and wide: "Pw \<le> G * Cw/(6 * L)" "Xw \<le> Cw/(12 * L)" "M \<le> 8 * (Cr+Cw)"
    and knobs: "b * N \<le> 87 * L" "b * tau * J \<le> K * L" "tau * G^2 \<le> L" "1 \<le> tau" "0 \<le> K"
  shows "N * (2 * R+Pr) + N * G * (2 * Pr+Xr) + J * (2 * M+Pw) + J * G * (2 * Pw+Xw)
    \<le> (261+17 * K) * L * (Cr+Cw)/(b * tau)"
proof -
  have g: "0 \<le> G" using G by linarith
  have gg: "G \<le> G^2" using mult_left_mono[OF G g] by (simp add: power2_eq_square)
  have g2: "G^2 \<le> L" using mult_right_mono[OF knobs(4), of "G^2"] knobs(3) by simp
  have r: "R \<le> Cr/tau" using positive residual(1) by (simp add: le_divide_eq mult.commute)
  have rp: "G * Cr/L \<le> Cr/tau"
  proof -
    have "tau * G \<le> L" by (rule order_trans[OF mult_left_mono[OF gg] knobs(3)]) (use positive in linarith)
    from mult_right_mono[OF this nonneg(1)] show ?thesis using positive
      by (simp add: field_simps algebra_simps)
  qed
  have rr: "G^2 * Cr/L \<le> Cr/tau" using mult_right_mono[OF knobs(3) nonneg(1)] positive
    by (simp add: field_simps algebra_simps)
  have ww: "G^2 * Cw/L \<le> Cw" using mult_right_mono[OF g2 nonneg(2)] positive
    by (simp add: field_simps)
  have mul: "G * Pr \<le> (G^2 * Cr/L)/4" "G * Xr \<le> (G * Cr/L)/9"
    "G * Pw \<le> (G^2 * Cw/L)/6" "G * Xw \<le> (G * Cw/L)/12"
    using mult_left_mono[OF residual(2) g] mult_left_mono[OF residual(3) g]
      mult_left_mono[OF wide(1) g] mult_left_mono[OF wide(2) g]
    by (simp_all add: algebra_simps power2_eq_square)
  have gp: "G * Cw/L \<le> G^2 * Cw/L" by (intro divide_right_mono mult_right_mono gg nonneg) (use positive in simp)
  have pr: "Pr \<le> (Cr/tau)/4"
    by (rule order_trans[OF _ divide_right_mono[OF rp, of 4]]) (use residual(2) in \<open>simp_all add: divide_divide_eq_right mult.commute\<close>)
  have rparts: "G * Pr \<le> (Cr/tau)/4" "G * Xr \<le> (Cr/tau)/9"
  proof -
    show "G * Pr \<le> (Cr/tau)/4" by (rule order_trans[OF mul(1) divide_right_mono[OF rr]]) simp
    show "G * Xr \<le> (Cr/tau)/9" by (rule order_trans[OF mul(2) divide_right_mono[OF rp]]) simp
  qed
  have pw: "Pw \<le> Cw/6"
    by (rule order_trans[OF _ divide_right_mono[OF order_trans[OF gp ww], of 6]])
      (use wide(1) in \<open>simp_all add: divide_divide_eq_right mult.commute\<close>)
  have wparts: "G * Pw \<le> Cw/6" "G * Xw \<le> Cw/12"
  proof -
    show "G * Pw \<le> Cw/6" by (rule order_trans[OF mul(3) divide_right_mono[OF ww]]) simp
    show "G * Xw \<le> Cw/12" by (rule order_trans[OF mul(4) divide_right_mono[OF order_trans[OF gp ww]]]) simp
  qed
  have distrib: "G * (2 * P+X) = 2 * (G * P)+G * X" for P X by (simp add: distrib_left mult_ac)
  have two: "0 \<le> (2::real)" by simp
  have rnon: "0 \<le> Cr/tau" using positive nonneg by simp
  have rcoef: "2 * z+z/4+(2 * (z/4)+z/9) \<le> 3 * z" if "0 \<le> z" for z :: real
  proof -
    have "2 * z+z/4+(2 * (z/4)+z/9) = (2+1/4+(2 * (1/4)+1/9)) * z"
      by (simp only: distrib_left distrib_right divide_inverse mult_ac mult_1)
    also have "\<dots> \<le> 3 * z" by (rule mult_right_mono[OF _ that]) (simp add: field_simps)
    finally show ?thesis .
  qed
  have r1: "2 * R+Pr + G * (2 * Pr+Xr) \<le> 3 * (Cr/tau)"
  proof -
    have "2 * R+Pr + G * (2 * Pr+Xr) \<le> 2 * (Cr/tau)+(Cr/tau)/4 + (2 * ((Cr/tau)/4)+(Cr/tau)/9)"
      unfolding distrib by (rule add_mono[OF add_mono[OF mult_left_mono[OF r two] pr]
        add_mono[OF mult_left_mono[OF rparts(1) two] rparts(2)]])
    also have "\<dots> \<le> 3 * (Cr/tau)" by (rule rcoef[OF rnon])
    finally show ?thesis .
  qed
  have w1: "2 * M+Pw + G * (2 * Pw+Xw) \<le> 17 * (Cr+Cw)"
  proof -
    have "2 * M+Pw + G * (2 * Pw+Xw) \<le> 2 * (8 * (Cr+Cw))+Cw/6 + (2 * (Cw/6)+Cw/12)"
      unfolding distrib by (rule add_mono[OF add_mono[OF mult_left_mono[OF wide(3) two] pw]
        add_mono[OF mult_left_mono[OF wparts(1) two] wparts(2)]])
    also have "\<dots> = 16 * (Cr+Cw) + (1/6 + (2 * (1/6)+1/12)) * Cw"
      by (simp only: distrib_left distrib_right divide_inverse mult_ac mult_1; simp)
    also have "\<dots> \<le> 16 * (Cr+Cw) + (Cr+Cw)"
    proof (rule add_left_mono)
      have "(1/6 + (2 * (1/6)+1/12)) * Cw \<le> 1 * Cw"
        by (rule mult_right_mono[OF _ nonneg(2)]) (simp add: field_simps)
      also have "\<dots> \<le> Cr+Cw" using nonneg(1) by simp
      finally show "(1/6 + (2 * (1/6)+1/12)) * Cw \<le> Cr+Cw" .
    qed
    also have "\<dots> = 17 * (Cr+Cw)" by algebra
    finally show ?thesis .
  qed
  have p: "0 \<le> Cr+Cw" using nonneg by simp
  have den: "0 < b * tau" using positive by simp
  have rc: "N * (3 * (Cr/tau)) \<le> 261 * L * Cr/(b * tau)"
  proof -
    have "N * (3 * (Cr/tau)) * (b * tau) = 3 * (b * N) * Cr"
      using positive by (simp add: field_simps; algebra)
    also have "\<dots> \<le> 261 * L * Cr"
      using mult_right_mono[OF mult_left_mono[OF knobs(1), of 3] nonneg(1)] by (simp add: mult.assoc)
    finally show ?thesis by (simp only: pos_le_divide_eq[OF den])
  qed
  have wc: "J * (17 * (Cr+Cw)) \<le> 17 * K * L * (Cr+Cw)/(b * tau)"
  proof -
    have "J * (17 * (Cr+Cw)) * (b * tau) = 17 * (b * tau * J) * (Cr+Cw)" by algebra
    also have "\<dots> \<le> 17 * K * L * (Cr+Cw)"
      using mult_right_mono[OF mult_left_mono[OF knobs(2), of 17] p] by (simp add: mult.assoc)
    finally show ?thesis by (simp only: pos_le_divide_eq[OF den])
  qed
  have rr': "261 * L * Cr/(b * tau) \<le> 261 * L * (Cr+Cw)/(b * tau)"
    using positive nonneg by (intro divide_right_mono mult_left_mono) simp_all
  have "N * (2 * R+Pr) + N * G * (2 * Pr+Xr) + J * (2 * M+Pw) + J * G * (2 * Pw+Xw) =
      N * (2 * R+Pr + G * (2 * Pr+Xr)) + J * (2 * M+Pw + G * (2 * Pw+Xw))" by algebra
  also have "\<dots> \<le> N * (3 * (Cr/tau)) + J * (17 * (Cr+Cw))"
    by (rule add_mono[OF mult_left_mono[OF r1 nonneg(3)] mult_left_mono[OF w1 nonneg(4)]])
  also have "\<dots> \<le> 261 * L * (Cr+Cw)/(b * tau) + 17 * K * L * (Cr+Cw)/(b * tau)"
    by (rule add_mono[OF order_trans[OF rc rr'] wc])
  also have "\<dots> = (261+17 * K) * L * (Cr+Cw)/(b * tau)"
    by (simp only: add_divide_distrib[symmetric]; rule arg_cong[where f="\<lambda>x. x/(b * tau)"]; algebra)
  finally show ?thesis .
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

lemma deep_exponent_rate:
  fixes x b tau :: real
  assumes "0 \<le> x" "0 < b" "b \<le> 3 * tau"
  shows "x/(b * tau) \<le> 3 * x/b^2"
proof -
  have "b * b \<le> b * (3 * tau)" by (rule mult_left_mono[OF assms(3)]) (use assms in simp)
  then have lo: "b^2/3 \<le> b * tau" by (simp add: field_simps power2_eq_square mult_ac)
  have "x/(b * tau) \<le> x/(b^2/3)" by (rule frac_le[OF assms(1) order_refl _ lo]) (use assms in simp)
  then show ?thesis by (simp add: divide_divide_eq_right mult.commute)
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

end
