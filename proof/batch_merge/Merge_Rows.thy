section \<open>Paying for the rows inspected by a merge\<close>
theory Merge_Rows
  imports Merge_Input
begin

lemma merge_row_estimate:
  fixes a b c x y i j :: nat
  assumes "a \<le> x" "b + c \<le> y"
  shows "i + 180*y + 50*a + 20*c + 30*b + 61*i + 20*j + 81 \<le> 256*(y+x+i+j+1)"
    "a + 2*i + 1 \<le> 256*(y+x+i+j+1)" "j + 3 \<le> 256*(y+x+i+j+1)"
  using assms unfolding distrib_left by linarith+

context word_rows
begin

definition merge_ticks where
  "merge_ticks tree = 256 * (merge_bill region_mass tree +
     sum_list (map (region_mass \<circ> fst) (node_kids tree)) +
     length (node_kids tree) + length (node_outer tree) + 1)"

end

context band_word_ram
begin

lemma merge_rows:
  assumes nd: "nsorted (RNode Ps ks t bi outs wd bo)"
    and law: "band_lawful edges c d (nabs (RNode Ps ks t bi outs wd bo))"
    and dom: "set Ps \<subseteq> V"
  defines "tree \<equiv> nabs (RNode Ps ks t bi outs wd bo)"
  shows "sorted_wrt (<) Ps" "set Ps \<subseteq> {..<N}"
    "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
    "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
      (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
    "length ks + 180 * merge_bill region_mass tree +
        50 * sum_list (map (length \<circ> fst) ks) + 20 * sum_list (map (length \<circ> snd) outs) +
        30 * length Ps + 61 * length ks + 20 * length outs + 81 \<le> merge_ticks tree"
    "sum_list (map (length \<circ> fst) ks) + 2 * length ks + 1 \<le> merge_ticks tree"
    "length outs + 3 \<le> merge_ticks tree"
proof -
  let ?ksA = "kid_sets ks" and ?outsA = "outer_sets outs"
  have nab: "nabs (RNode Ps ks t bi outs wd bo) = Band_Node (set Ps) ?ksA t bi ?outsA wd bo" by (simp add: nabs_def)
  have so: "sorted_wrt (<) Ps" "\<forall>z\<in>set ks. sorted_wrt (<) (fst z)" "\<forall>z\<in>set outs. sorted_wrt (<) (snd z)"
    using nd by (simp_all add: nsorted_def)
  have PsN: "set Ps \<subseteq> {..<N}" using dom by simp
  have pad: "padded_refinement edges c t (set Ps) (map fst ?ksA)"
    using law unfolding nab band_lawful_def band_node.case by blast
  have ku: "\<Union>(set (map fst ?ksA)) = set Ps" by (rule refinement_union[OF pad])
  have ksub: "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
  proof
    fix z assume z: "z \<in> set ks"
    have "set (fst z) \<in> set (map fst ?ksA)" using z by (auto simp: case_prod_unfold)
    then show "sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps" using ku so(2) z by blast
  qed
  have osub: "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
      (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
  proof
    fix z assume z: "z \<in> set outs"
    have m: "(fst z, set (snd z)) \<in> set ?outsA" using z by (auto simp: case_prod_unfold)
    have a: "set (snd z) \<subseteq> set Ps" by (rule lawful_outs[OF law[unfolded nab] m])
    have b: "case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i))"
    proof (cases "fst z")
      case (Some i)
      have m': "(Some i, set (snd z)) \<in> set ?outsA" using m Some by simp
      have h: "i < length ?ksA \<and> set (snd z) \<subseteq> fst (?ksA ! i)" by (rule lawful_src[OF law[unfolded nab] m'])
      then have il: "i < length ks" by simp
      have "fst (?ksA ! i) = set (fst (ks ! i))" using il by (simp add: case_prod_unfold)
      then show ?thesis using Some h il by simp
    qed simp
    show "sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
      (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))" using so(3) z a b by blast
  qed
  show "sorted_wrt (<) Ps" "set Ps \<subseteq> {..<N}" by (rule so(1), rule PsN)
  show "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps" by (rule ksub)
  show "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
      (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
    by (rule osub)
  have len: "length xs \<le> region_mass (set xs)"
    if "sorted_wrt (<) xs" "set xs \<subseteq> set Ps" for xs
    using card_vol_masses[OF subset_trans[OF that(2) dom]] distinct_card[of xs] that(1)
    by (simp add: strict_sorted_iff)
  have p: "length Ps \<le> region_mass (set Ps)" by (rule len[OF so(1) subset_refl])
  have k: "sum_list (map (length \<circ> fst) ks) \<le> sum_list (map (region_mass \<circ> fst) (node_kids tree))"
    unfolding tree_def nab band_node.sel map_map
    by (rule sum_list_mono) (auto simp: case_prod_unfold intro: len dest: bspec[OF ksub])
  have o': "sum_list (map (length \<circ> snd) outs) \<le> sum_list (map (\<lambda>z. region_mass (set (snd z))) outs)"
    by (rule sum_list_mono) (auto intro: len dest: bspec[OF osub])
  have bill: "length Ps + sum_list (map (length \<circ> snd) outs) \<le> merge_bill region_mass tree"
    unfolding tree_def merge_bill_rnode by (simp only: mult_Suc; use p o' in linarith)
  have l: "length (node_kids tree) = length ks" "length (node_outer tree) = length outs"
    unfolding tree_def nab by simp_all
  show "length ks + 180 * merge_bill region_mass tree +
        50 * sum_list (map (length \<circ> fst) ks) + 20 * sum_list (map (length \<circ> snd) outs) +
        30 * length Ps + 61 * length ks + 20 * length outs + 81 \<le> merge_ticks tree"
    unfolding merge_ticks_def l by (rule merge_row_estimate(1)[OF k bill])
  show "sum_list (map (length \<circ> fst) ks) + 2 * length ks + 1 \<le> merge_ticks tree"
    unfolding merge_ticks_def l by (rule merge_row_estimate(2)[OF k bill])
  show "length outs + 3 \<le> merge_ticks tree" unfolding merge_ticks_def l by (rule merge_row_estimate(3)[OF k bill])
qed

end
end
