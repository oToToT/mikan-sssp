section \<open>Concrete rows of a chain of merges\<close>
theory Layer_Model
  imports "Mikan_Layer_Chain.Close_Levels_W"
begin

type_synonym layer_sets = "(nat option \<times> nat set) list"

abbreviation sorted_rows :: "layer_sets \<Rightarrow> (nat option \<times> nat list) list" where
  "sorted_rows os \<equiv> map (\<lambda>z. (fst z,sorted_list_of_set (snd z))) os"

abbreviation trim_rows :: "nat set \<Rightarrow> layer_sets \<Rightarrow> layer_sets" where
  "trim_rows U os \<equiv> map (\<lambda>z. (fst z,snd z \<inter> U)) os"

lemma layer_sets_sub:
  assumes ok: "layers_ok E c d ks P ((os,w,bo)#ls)"
  shows "\<forall>z\<in>set os. snd z \<subseteq> P" "band_union os \<subseteq> P"
proof -
  obtain tr where tr: "verts tr=P" "map snd os = pieces w tr"
    using ok unfolding layers_ok.simps by blast
  have un: "\<Union>(set (map snd os)) = P" by (simp only: tr pieces_union)
  show "\<forall>z\<in>set os. snd z \<subseteq> P" "band_union os \<subseteq> P"
    using un unfolding band_union_def by (auto; blast)+
qed

lemma sorted_rows_union:
  assumes f: "\<forall>z\<in>set os. finite (snd z)"
  shows "none_union (sorted_rows os) = band_union os"
  unfolding none_union_def band_union_def filter_map map_map comp_def fst_conv snd_conv
    by (rule arg_cong[where f=Union], rule arg_cong[where f=set], rule map_cong[OF refl]) (use f in simp)

lemma sorted_band_filter:
  fixes vs :: "nat list"
  assumes s: "sorted_wrt (<) vs" and f: "\<forall>z\<in>set os. finite (snd z)"
  shows "active_band vs (sorted_rows os) = sorted_list_of_set (set vs \<inter> band_union os)"
proof -
  have S: "sorted_wrt (<) (active_band vs (sorted_rows os))" by (rule sorted_wrt_filter[OF s])
  have E: "set (active_band vs (sorted_rows os)) = set vs \<inter> band_union os"
    unfolding sorted_rows_union[OF f] by auto
  show ?thesis unfolding E[symmetric] sorted_list_of_set_sort_remdups
    using S by (simp add: strict_sorted_iff distinct_remdups_id sorted_sort_id)
qed

lemma sorted_band_rows:
  assumes f: "\<forall>z\<in>set os. finite (snd z)" and g: "\<forall>z\<in>set xs. finite (snd z)"
  shows "active_rows (sorted_rows os) (sorted_rows xs) = sorted_rows (trim_rows (band_union os) xs)"
  unfolding map_map comp_def fst_conv snd_conv
  by (rule map_cong[OF refl]) (use g in \<open>simp add: sorted_band_filter[OF strict_sorted_list_of_set f]\<close>)

definition assigned_rows :: "(nat set \<times> nat) list \<Rightarrow> region_labels list \<Rightarrow> bool" where
  "assigned_rows ks srcs \<longleftrightarrow> length srcs = length ks \<and>
     (\<forall>i<length ks. set (fst (srcs!i)) = fst (ks!i) \<and> sorted_wrt (<) (fst (srcs!i)))"

locale layer_model = signed_rows N st to eid cst E c for N st to eid cst E c +
  fixes X d Q ks t bi srcs
  assumes cover: "padded_refinement E c t Q (map fst ks)" "1 \<le> t" "2*d \<le> Suc bi * t"
    and domain: "Q \<subseteq> X" "X \<subseteq> {..<N}" "call_inv E c X d" "1 \<le> d"
    and labels: "assigned_rows ks srcs" "\<forall>z\<in>set srcs. source_ok z"
begin

lemma source_count: "length srcs = length ks" using labels(1) unfolding assigned_rows_def by blast
lemma source_nth: "i<length ks \<Longrightarrow> set (fst (srcs!i)) = fst (ks!i)"
  using labels(1) unfolding assigned_rows_def by blast
lemma source_order: "z\<in>set srcs \<Longrightarrow> sorted_wrt (<) (fst z)"
  using labels(1) unfolding assigned_rows_def by (auto simp: in_set_conv_nth)
lemma finite_X: "finite X" by (rule finite_subset[OF domain(2)]) simp
lemma finite_layer: "P \<subseteq> Q \<Longrightarrow> finite P"
  by (rule finite_subset[OF _ finite_X]) (use domain(1) in blast)

abbreviation "run_layer P ls \<equiv> merge_layers sorted_list_of_set combine srcs bi P ls"

lemma reply:
  assumes P: "P \<subseteq> Q" and ok: "layers_ok E c d ks P ls"
  shows "good_reply (sorted_list_of_set P) (run_layer P ls)"
proof -
  have ord: "distinct (sorted_list_of_set A) \<and> set (sorted_list_of_set A) = A" if "A \<subseteq> X" for A
    using finite_subset[OF that finite_X] by simp
  have child: "valid_region E c A (sorted_list_of_set A)
      (snd (restrict_to (srcs!i) (sorted_list_of_set A)))" if i: "i<length ks" and sub: "A \<subseteq> fst (ks!i)" for i A
  proof -
    obtain us ys where z: "srcs!i=(us,ys)" by (cases "srcs!i")
    have v: "valid_region E c (set us) us ys" using bspec[OF labels(2) nth_mem[of i srcs]] i
      by (simp add: source_count z source_ok_def)
    have au: "A \<subseteq> set us" using sub source_nth[OF i] by (simp add: z)
    have f: "finite A" by (rule finite_subset[OF au]) simp
    have incl: "set (sorted_list_of_set A) \<subseteq> set us" using au f by simp
    show ?thesis using restrict_valid[OF v distinct_sorted_list_of_set incl lower] f by (simp add: z)
  qed
  show ?thesis using merge_layers_correct[OF cover domain(1,2) finite_X domain(3,4) ord
     source_count source_nth child P ok] finite_layer[OF P] by simp
qed

lemma layer_sub:
  assumes ok: "layers_ok E c d ks P ((os,w,bo)#ls)" and p: "P \<subseteq> Q"
  shows "band_union os \<subseteq> Q" "\<forall>z\<in>set os. finite (snd z)"
  using layer_sets_sub[OF ok] p finite_layer[OF p] by (blast intro: finite_subset)+

lemma union_active:
  assumes ok: "layers_ok E c d ks P ((os,w,bo)#ls)" and p: "P \<subseteq> Q"
  shows "active_band (sorted_list_of_set P) (sorted_rows os) = sorted_list_of_set (band_union os)"
  using sorted_band_filter[where vs="sorted_list_of_set P", OF _ layer_sub(2)[OF ok p]]
    finite_layer[OF p] layer_sets_sub(2)[OF ok] by (simp add: Int_absorb1)

lemma ready:
  assumes ok: "layers_ok E c d ks P ((os,w,bo)#ls)" and p: "P \<subseteq> Q"
  shows "ready_level (sorted_list_of_set P) srcs (sorted_rows os)"
proof -
  note f = finite_layer[OF p]
  note u = union_active[OF ok p]
  note band = finite_layer[OF layer_sub(1)[OF ok p]]
  have pn: "P \<subseteq> {..<N}" using p domain(1,2) by blast
  have row: "layer_out srcs (sorted_list_of_set P) (sorted_list_of_set (band_union os))
       (fst z, sorted_list_of_set (snd z))" if z: "z\<in>set os" for z
  proof -
    note a = bspec[OF layer_sets_sub(1)[OF ok] z]
    note g = bspec[OF layer_sub(2)[OF ok p] z]
    show ?thesis
    proof (cases "fst z")
      case None
      have mem: "z \<in> set (filter (\<lambda>z. fst z=None) os)" using z None by simp
      have "snd z \<subseteq> band_union os" unfolding band_union_def
        by (rule Union_upper, unfold set_map, rule imageI[OF mem])
      then show ?thesis by (simp add: layer_out_def None a f g band)
    next
      case (Some i)
      have "(Some i, snd z) \<in> set os" using z by (simp add: Some[symmetric])
      then have h: "i < length ks \<and> snd z \<subseteq> fst (ks!i)"
        using ok unfolding layers_ok.simps by blast
      then show ?thesis by (simp add: layer_out_def Some a f g source_count source_nth)
    qed
  qed
  show ?thesis unfolding ready_level_def u using row pn f by auto
qed

lemma base_eq:
  assumes ok: "layers_ok E c d ks P ((os,w,bo)#ls)" and p: "P \<subseteq> Q"
  shows "base_answer (sorted_list_of_set P) srcs (sorted_rows os) bi = run_layer (band_union os) []"
  unfolding union_active[OF ok p] merge_layers.simps
  proof -
  have h: "active_band (fst z) (sorted_rows os) = sorted_list_of_set (set (fst z) \<inter> band_union os)"
    if "z \<in> set srcs" for z by (rule sorted_band_filter[OF source_order[OF that] layer_sub(2)[OF ok p]])
  show "combine (sorted_list_of_set (band_union os))
      (map (\<lambda>z. restrict_to z (active_band (fst z) (sorted_rows os))) srcs) bi =
    combine (sorted_list_of_set (band_union os))
      (map (\<lambda>z. restrict_to z (sorted_list_of_set (set (fst z) \<inter> band_union os))) srcs) bi"
    by (simp only: h cong: map_cong)
qed

lemma initial:
  assumes ok: "layers_ok E c d ks P ((os,w,bo)#ls)" and p: "P \<subseteq> Q"
  shows "base_ready (sorted_list_of_set P) srcs bi (sorted_rows os)"
  apply (subst base_eq[OF ok p])
  unfolding union_active[OF ok p] by (rule reply[OF layer_sub(1)[OF ok p]]) simp

lemma ascent_eq:
  assumes ok: "layers_ok E c d ks P ((os,w,bo)#ls)" and p: "P \<subseteq> Q"
  shows "ascend_result (sorted_list_of_set P) srcs (sorted_rows os) bo
     (active_band (sorted_list_of_set P) (sorted_rows os)) (run_layer (band_union os) ls) =
     run_layer P ((os,w,bo)#ls)"
  unfolding union_active[OF ok p] ascend_result_def merge_layers.simps(2) Let_def
  by (simp only: map_map comp_def fst_conv snd_conv case_prod_unfold)

lemma single_eq:
  assumes ok: "layers_ok E c d ks P [(os,w,bo)]" and p: "P \<subseteq> Q"
  shows "level_result (sorted_list_of_set P) srcs bi (sorted_rows os) bo = run_layer P [(os,w,bo)]"
  by (subst base_eq[OF ok p], rule ascent_eq[OF ok p])

end
end
