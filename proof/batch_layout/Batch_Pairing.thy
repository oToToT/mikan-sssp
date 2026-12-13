section \<open>Matching exact and padded leaves in the stored division\<close>
theory Batch_Pairing
  imports "Mikan_Batch_Pass.Batch_Stage_W" "Mikan_Batch_Pass.Batch_Heavy_W"
begin

text \<open>The outer merge alternates leaves and separating bands. Its even
  entries are precisely the exact sets, in the order of the inner merge.\<close>

lemma piece_slots: "Suc (length (pieces w tr)) = 2 * length (leaves tr)"
proof (induction tr)
  case (Leaf A) then show ?case by simp
next
  case (Cut h r lo hi)
  have "Suc (length (pieces w (Cut h r lo hi))) =
    Suc (length (pieces w lo)) + Suc (length (pieces w hi))" by simp
  also have "\<dots> = 2 * length (leaves (Cut h r lo hi))"
    unfolding Cut.IH by (simp add: distrib_left)
  finally show ?case .
qed

lemma piece_even:
  assumes "i < length (leaves tr)"
  shows "pieces w tr ! (2*i) = leaves tr ! i"
  using assms
proof (induction tr arbitrary: i)
  case (Leaf A)
  then show ?case by simp
next
  case (Cut h r lo hi)
  note len = piece_slots[of w lo]
  show ?case
  proof (cases "i < length (leaves lo)")
    case True
    have "2*i < length (pieces w lo)" using len True by arith
    then show ?thesis using True Cut.IH(1)[OF True] by (simp add: mid_nth nth_append)
  next
    case False
    have j: "i - length (leaves lo) < length (leaves hi)" using Cut.prems False by (simp; arith)
    have lt: "length (pieces w lo) < 2*i" using len False by arith
    have eq: "2*i - Suc (length (pieces w lo)) = 2*(i - length (leaves lo))"
      by (simp only: len right_diff_distrib)
    show ?thesis using False lt Cut.IH(2)[OF j] by (simp add: mid_nth eq nth_append)
  qed
qed

lemma deep_child_within: "z \<in> set (deep_children A plan) \<Longrightarrow> fst z \<subseteq> A"
  by (induction plan arbitrary: A) (auto simp: low_pad_def high_pad_def)

definition node_candidates :: "wrows \<Rightarrow> candidate_row list" where
  "node_candidates rows = map (\<lambda>i. (snd (the (snd rows ! (2*i))),the (fst rows ! i)))
    [0..<length (fst rows)]"

lemma candidate_count[simp]: "length (node_candidates (ks,os)) = length ks"
  by (simp add: node_candidates_def)

lemma candidate_nth:
  "i < length ks \<Longrightarrow> node_candidates (ks,os) ! i = (snd (the (os ! (2*i))),the (ks ! i))"
  by (simp add: node_candidates_def)

lemma candidate_match:
  assumes nd: "wnode_full (ks,t,bi,os,w,bo)" and len: "Suc (length os) = 2*length ks"
  shows "rows_match (node_candidates (ks,os)) (ks,os)"
proof -
  have ok: "2*i < length os" if "i < length ks" for i using len that by arith
  show ?thesis unfolding rows_match_def fst_conv snd_conv candidate_count
    by (intro conjI order_refl allI impI ok)
       (use wnode_full_slot[OF nd] ok in \<open>fastforce simp: candidate_nth split: option.splits\<close>)+
qed


lemma candidates_decode:
  assumes kd: "map (\<lambda>(vs,e). (set vs,e)) (map the ks) = deep_children A plan"
    and os: "map (\<lambda>z. set (snd (the z))) os = pieces w (deep_exact A plan)"
  defines "rs \<equiv> node_candidates (ks,os)"
  shows "Suc (length os) = 2*length ks"
    "map set (exact_part rs) = leaves (deep_exact A plan)"
    "pair_fields rs = deep_children A plan"
proof -
  let ?tr = "deep_exact A plan"
  have count: "length (leaves ?tr) = length ks"
    using list_all2_lengthD[OF deep_exact_in_children[where plan=plan and Q=A, OF subset_refl]]
      arg_cong[OF kd, of length] by simp
  show len: "Suc (length os) = 2*length ks"
    using arg_cong[OF os, of length] piece_slots[of w ?tr] count by simp
  show "map set (exact_part rs) = leaves ?tr"
  proof (rule nth_equalityI)
    show "length (map set (exact_part rs)) = length (leaves ?tr)" by (simp add: rs_def count)
    fix i assume i: "i < length (map set (exact_part rs))"
    then have ii: "i < length ks" by (simp add: rs_def)
    have j: "2*i < length os" using len ii by arith
    have eq: "pieces w ?tr ! (2*i) = leaves ?tr ! i" by (rule piece_even) (simp add: count ii)
    show "map set (exact_part rs) ! i = leaves ?tr ! i"
      using eq by (simp add: rs_def ii j candidate_nth flip: os)
  qed
  show "pair_fields rs = deep_children A plan" unfolding kd[symmetric]
    by (rule nth_equalityI) (simp_all add: rs_def candidate_nth case_prod_beta)
qed

context band_ram
begin

lemma check_candidates:
  assumes kd: "map (\<lambda>(vs,e). (set vs,e)) (map the ks) = deep_children A plan"
    and os: "map (\<lambda>z. set (snd (the z))) os = pieces wd (deep_exact A plan)"
    and sr: "nsorted (wnab Ps (ks,t,bi,os,v,bo))" and A: "A \<subseteq> V"
  shows "valid_rows (node_candidates (ks,os))"
proof -
  have kid: "distinct (fst (the z)) \<and> set (fst (the z)) \<subseteq> V" if z: "z \<in> set ks" for z
  proof -
    have mem: "(set (fst (the z)),snd (the z)) \<in> set (deep_children A plan)"
      unfolding kd[symmetric] by (simp add: case_prod_beta image_iff, rule bexI[OF _ z], simp)
    have sub: "set (fst (the z)) \<subseteq> A" using deep_child_within[OF mem] by simp
    show ?thesis using sub A sr z unfolding nsorted_def wnab_def by (auto simp: strict_sorted_iff)
  qed
  have core: "distinct (snd (the z)) \<and> set (snd (the z)) \<subseteq> V" if z: "z \<in> set os" for z
  proof -
    obtain i where i: "i < length os" "os ! i = z" using z by (metis in_set_conv_nth)
    have j: "i < length (pieces wd (deep_exact A plan))" unfolding os[symmetric] using i by simp
    have sub: "set (snd (the z)) \<subseteq> A" using pieces_sub[OF j] by (simp add: i flip: os)
    show ?thesis using sub A sr z unfolding nsorted_def wnab_def by (auto simp: strict_sorted_iff)
  qed
  have slot: "2*i < length os" if "i < length ks" for i
    using candidates_decode(1)[OF kd os] that by arith
  show ?thesis unfolding valid_rows_def node_candidates_def
    using kid[OF nth_mem] core[OF nth_mem[OF slot]] by force
qed

theorem node_division_rows:
  assumes A: "A \<subseteq> V" and full: "wnode_full (ks,t,bi,os,v,bo)"
    and sort: "nsorted (wnab Ps (ks,t,bi,os,v,bo))"
    and nd: "nabs (wnab Ps (ks,t,bi,os,v,bo)) = residual_band_node X (2^e_pass) A"
  shows "rows_match (node_candidates (ks,os)) (ks,os)"
    "division_rows X A (node_candidates (ks,os))"
    "Suc (length os) = 2 * length ks"
proof -
  let ?tr = "deep_exact A (batch_plan X (2^e_pass) A)"
  have kd: "map (\<lambda>(vs,e). (set vs,e)) (map the ks) = batch_kids X (2^e_pass) A"
    and sets: "map (\<lambda>(q,l). (q,set l)) (map (\<lambda>z. (tagab (fst (the z)),snd (the z))) os)
      = tagged_pieces (min B.lw B.hw) ?tr"
    using nd unfolding wnab_def nabs_def residual_band_node_def deep_band_node_def prod.case rnode.case
    by (simp only: band_node.inject; blast)+
  have out: "map (\<lambda>z. set (snd (the z))) os = pieces (min B.lw B.hw) ?tr"
    using arg_cong[OF sets, of "map snd"] by (simp add: tagged_pieces_sets comp_def)
  note dc = candidates_decode[OF kd out]
  show "Suc (length os) = 2 * length ks" by (rule dc(1))
  show "rows_match (node_candidates (ks,os)) (ks,os)" by (rule candidate_match[OF full dc(1)])
  show "division_rows X A (node_candidates (ks,os))"
    unfolding division_rows_def using check_candidates[OF kd out sort A] dc by blast
qed

end

end
