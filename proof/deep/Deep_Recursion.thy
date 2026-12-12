section \<open>Using the deep split in the potential recursion\<close>
theory Deep_Recursion
  imports Deep_Budget Deep_Parameters
begin

datatype deep_shape =
    Deep_Heavy band_node
  | Deep_Frontier band_node band_node

fun deep_requests where
  "deep_requests (Deep_Heavy node) = node_kids node"
| "deep_requests (Deep_Frontier residual wide) =
     node_kids residual @ filter (\<lambda>K. fst K \<noteq> node_domain residual) (node_kids wide)"

fun deep_shape_ok where
  "deep_shape_ok E c P d (Deep_Heavy node) =
    (node_domain node = P \<and> band_lawful E c d node)"
| "deep_shape_ok E c P d (Deep_Frontier residual wide) =
    (node_domain wide = P \<and> node_domain residual \<subseteq> P \<and>
      band_lawful E c d residual \<and> band_lawful E c d wide)"

fun execute_deep_shape where
  "execute_deep_shape order join solve (Deep_Heavy node) = execute_band order join solve node"
| "execute_deep_shape order join solve (Deep_Frontier residual wide) = execute_deep order join solve residual wide"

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
  case (Deep_Frontier residual wide)
  have node: "node_domain wide = P" "node_domain residual \<subseteq> P"
      "band_lawful E c d residual" "band_lawful E c d wide"
    using ok by (simp_all add: Deep_Frontier)
  have run: "region_answer E c (node_domain wide) (order (node_domain wide)) (execute_deep order combine solve residual wide)"
    by (rule execute_deep_correct[OF node(3,4,2) _ P d order]) (use node(1) kids in \<open>auto simp: Deep_Frontier\<close>)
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
