section \<open>Expanding a padded set and its exact subset\<close>
theory Expand_W
  imports Split_Mass
begin

text \<open>The search visits the entire padded piece. The inherited exact
  set is consumed only after the new cut has been chosen. Each row can
  then be addressed by its position in the depth-first traversal.\<close>

type_synonym wexpansion = "nat \<times> wrows \<times> wrws"
abbreviation "wexpansion_assn TY \<equiv> wbcw TY \<times>\<^sub>a wrows_assn TY \<times>\<^sub>a wrws_assn TY"

definition wrestrict_rows :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> wsized_node \<Rightarrow> wrws
    \<Rightarrow> (wexpansion,ecost) nrest" where
  "wrestrict_rows TY xs z mem = (case z of (nk,no,ks,t,bi,os,v,bo) \<Rightarrow>
    case mem of (ua,wa,pa,qa,bk,ws) \<Rightarrow> doN {
      (os,ua) \<leftarrow> wclip_set TY xs no os ua;
      RETURN (nk,(ks,os),ua,wa,pa,qa,bk,ws) })"

definition wexpand_piece :: "'l::len2 itself \<Rightarrow> wb_config \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> wrws \<Rightarrow> (wexpansion,ecost) nrest" where
  "wexpand_piece TY cfg D d gridW vs xs mem = doN {
     (n,flat) \<leftarrow> wvs_flat_take TY vs;
     (node,work) \<leftarrow> wlocal_split TY cfg D d gridW flat n mem;
     mop_free flat;
     wrestrict_rows TY xs node work }"

sepref_register "wrestrict_rows TYPE('l::len2)" "wexpand_piece TYPE('l::len2)"

sepref_def wrestrict_rows_impl is "uncurry2 (PR_CONST (wrestrict_rows TYPE('l::len2)))"
  :: "(vs_assn TYPE('l))\<^sup>d *\<^sub>a (wsized_node_assn TYPE('l))\<^sup>d *\<^sub>a (wrws_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wexpansion_assn TYPE('l)"
  unfolding PR_CONST_def wrestrict_rows_def by sepref_solver

sepref_def wexpand_piece_impl is "uncurry6 (PR_CONST (wexpand_piece TYPE('l::len2)))"
  :: "(wb_config_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (wrws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wexpansion_assn TYPE('l)"
  unfolding PR_CONST_def wexpand_piece_def by sepref_solver

definition Kexpand :: "(char list,nat) acost" where
  "Kexpand = Kflat_row + Kwbshape + Kclip"

lemma wfR2_Kexpand: "wfR2 Kexpand" by (simp add: Kexpand_def wfR2_Kflat_row wfR2_Kwbshape wfR2_Kclip)

lemma Kexpand_parts: "Kflat_row \<le> Kexpand" "Kwbshape \<le> Kexpand" "Kclip \<le> Kexpand"
  unfolding Kexpand_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

abbreviation "ordered_kids ks \<equiv> map (\<lambda>(K,e). (sorted_list_of_set K,e)) ks"
abbreviation "ordered_outer os \<equiv> map (\<lambda>S. (0::nat,sorted_list_of_set S)) os"

context band_ram
begin

abbreviation "local_kids P \<equiv> node_kids (budget_shape P)"
abbreviation "local_pieces P A \<equiv> map (\<lambda>Z. Z \<inter> A) (local_outer_sets P)"

definition expansion where
  "expansion P A mem =
    (length (local_kids P),(map Some (ordered_kids (local_kids P)),map Some (ordered_outer (local_pieces P A))),mem)"

lemma split_fields:
  assumes x: "split_rows P Ps z"
  obtains ks os t bi v bo where
    "z = (length ks,length os,map Some ks,t,bi,map Some os,v,bo)"
    "ks = ordered_kids (local_kids P)"
    "map (\<lambda>r. set (snd r)) os = local_outer_sets P"
    "\<And>r. r \<in> set os \<Longrightarrow> sorted_wrt (<) (snd r)"
proof -
  obtain tree where tr: "sized_layout Ps tree z" "node_kids tree = local_kids P"
    "map snd (node_outer tree) = local_outer_sets P" using x unfolding split_rows_def by blast
  obtain a t bi c v bo where z: "z = (length a,length c,a,t,bi,c,v,bo)"
    and full: "wnode_full (a,t,bi,c,v,bo)" and sort: "nsorted (wnab Ps (a,t,bi,c,v,bo))"
    and eq: "nabs (wnab Ps (a,t,bi,c,v,bo)) = tree" by (rule layout_cases[OF tr(1)])
  let ?ks = "map the a" and ?os = "map the c"
  have fields: "map (\<lambda>(vs,e). (set vs,e)) ?ks = local_kids P"
    "map (\<lambda>r. set (snd r)) ?os = local_outer_sets P"
    using tr(2,3) unfolding eq[symmetric] nabs_def wnab_def by (simp_all add: comp_def)
  have sr: "sorted_wrt (<) (fst z)" if "z \<in> set ?ks" for z
    using sort that by (simp add: nsorted_def wnab_def, blast)
  have recover: "ordered_kids (map (\<lambda>(vs,e). (set vs,e)) ks) = ks"
    if sorted: "\<And>r. r \<in> set ks \<Longrightarrow> sorted_wrt (<) (fst r)" for ks
    unfolding map_map by (rule map_idI) (use sorted in \<open>auto simp: case_prod_unfold sorted_set_list\<close>)
  have kids: "?ks = ordered_kids (local_kids P)" unfolding fields(1)[symmetric] by (rule recover[OF sr, symmetric])
  have os: "sorted_wrt (<) (snd r)" if "r \<in> set ?os" for r
    using sort that by (simp add: nsorted_def wnab_def, blast)
  have za: "map Some ?ks = a" "map Some ?os = c" by (simp_all only: map_map flip: wnode_full_tables[OF full])
  have key: "z = (length ?ks,length ?os,map Some ?ks,t,bi,map Some ?os,v,bo)" by (simp only: z za length_map)
  show thesis by (rule that[OF key kids fields(2) os])
qed

lemma clip_sorted_rows:
  assumes rows: "map (\<lambda>x. set (snd x)) os = local_outer_sets P"
    and sort: "\<And>r. r \<in> set os \<Longrightarrow> sorted_wrt (<) (snd r)"
  shows "clip_table A os = map Some (ordered_outer (local_pieces P A))"
proof -
  have key: "sorted_list_of_set (set (snd r) \<inter> A) = filter (\<lambda>v. v \<in> A) (snd r)" if "r \<in> set os" for r
  proof -
    have z: "set (snd r) \<inter> A = set (filter (\<lambda>v. v \<in> A) (snd r))" by auto
    show ?thesis unfolding z by (rule sorted_set_list) (rule sorted_wrt_filter[OF sort[OF that]])
  qed
  show ?thesis unfolding rows[symmetric] map_map by (rule map_cong[OF refl]) (simp add: key)
qed

lemma restrict_rows:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and b: "6 \<le> b"
    and xs: "sorted_wrt (<) xs" "set xs \<subseteq> P"
    and z: "split_rows P Ps z" and mem: "split_memory B p work"
    and fit: "7 * G.vol P + 1 < max_snat LENGTH('l::len2)"
  shows "wrestrict_rows TYPE('l) xs z work \<le>
    SPECT (emb (\<lambda>r. r = expansion P (set xs) work) (lift_acost (((B.bG+49) * G.vol P) *m Kclip)))"
proof -
  obtain ks os t bi v bo where fields: "z = (length ks,length os,map Some ks,t,bi,map Some os,v,bo)"
    "ks = ordered_kids (local_kids P)" "map (\<lambda>r. set (snd r)) os = local_outer_sets P"
    and sort: "\<And>r. r \<in> set os \<Longrightarrow> sorted_wrt (<) (snd r)" by (rule split_fields[OF z], rule that; assumption)
  obtain ua wa pa qa mbk wm where work: "work = (ua,wa,pa,qa,mbk,wm)" by (cases work) auto
  have clear: "cleared ua" using mem unfolding split_memory_def work rws_ok_def prod.case by blast
  have sub: "set xs \<subseteq> {..<N}" using P xs region by blast
  have dist: "distinct xs" using xs(1) by (simp add: strict_sorted_iff)
  have xlen: "length xs \<le> G.vol P"
    by (rule order_trans[OF target_capacity(2)[OF dist refl subset_trans[OF xs(2) P(1)]] G.vol_mono[OF xs(2) P(1)]])
  have olen: "length os \<le> 7 * G.vol P" using local_lengths(2)[OF P mem] arg_cong[OF fields(3), of length] by simp
  have len: "length xs < max_snat LENGTH('l)" "length os < max_snat LENGTH('l)" using fit xlen olen by linarith+
  have row: "length (snd r) + length (snd r) + 1 < max_snat LENGTH('l)" "set (snd r) \<subseteq> {..<N}"
    if r: "r \<in> set os" for r
  proof -
    have hit: "set (snd r) \<in> set (local_outer_sets P)" unfolding fields(3)[symmetric] set_map by (rule imageI[OF r])
    have ps: "set (snd r) \<subseteq> P" by (rule local_containment[OF P(1) b hit])
    have d: "distinct (snd r)" using sort[OF r] by (simp add: strict_sorted_iff)
    have "length (snd r) \<le> G.vol P" by (rule order_trans[OF
        target_capacity(2)[OF d refl subset_trans[OF ps P(1)]] G.vol_mono[OF ps P(1)]])
    then show "length (snd r) + length (snd r) + 1 < max_snat LENGTH('l)" using fit by linarith
    show "set (snd r) \<subseteq> {..<N}" using ps P region by blast
  qed
  note cost = local_clip_limit[OF P b mem fields(3) sort xs]
  have scan: "wclip_set TYPE('l) xs (length os) (map Some os) ua \<le>
    SPECT (emb (\<lambda>r. r = (clip_table (set xs) os,ua)) (lift_acost ((6*length xs + clip_charge os + 2) *m Kclip)))"
    by (rule clip_set_spec[OF clear sub len row])
  note shape = clip_sorted_rows[OF fields(3) sort, where A="set xs"]
  show ?thesis unfolding wrestrict_rows_def fields(1) work prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF scan], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_retK[where n=0])
     apply (simp only: expansion_def fields(2) length_map shape)
    using cost by simp
qed

abbreviation "expand_rate \<equiv> split_rate + B.bG + 51"

definition expanded where
  "expanded B p P A z \<longleftrightarrow> (\<exists>work. z = expansion P A work \<and> split_memory B p work)"

theorem expand_piece:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and xs: "sorted_wrt (<) xs" "set xs \<subseteq> P"
    and mem: "split_memory B p z" and C: "bconst B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and data: "Tm < length btab" "length mass = N" and b: "6 \<le> b"
    and bud: "p + expand_rate * G.vol P \<le> B"
  shows "wexpand_piece TYPE('l) local_cfg D d B.lw Ps xs z \<le>
    SPECT (emb (expanded B (p + expand_rate * G.vol P) P (set xs)) (lift_acost ((expand_rate * G.vol P) *m Kexpand)))"
proof -
  let ?M = "G.vol P"
  have v: "1 \<le> ?M" by (rule G.vol_pos[OF P])
  have np: "length Ps \<le> ?M" by (rule target_capacity(2)[OF _ Ps(2) P(1)]) (use Ps(1) in \<open>simp add: strict_sorted_iff\<close>)
  have safe: "length Ps < max_snat LENGTH('l)" "7 * ?M + 1 < max_snat LENGTH('l)"
    using np cube_fit(1)[OF fit(1)] bud by (simp only: distrib_right; linarith)+
  have price: "length Ps + 1 + (split_rate * ?M + (B.bG+49) * ?M) \<le> expand_rate * ?M"
    using v np by (simp only: distrib_right; linarith)
  have room: "p + split_rate * ?M \<le> B" using bud price by linarith
  note take = spec_weaken[OF wvs_flat_take_spec[OF safe(1)] costmult_mono_right[OF Kexpand_parts(1)]]
  note build = spec_weaken[OF split_bound[OF P Ps mem C fit data b room] costmult_mono_right[OF Kexpand_parts(2)]]
  show ?thesis unfolding wexpand_piece_def
    apply (rule spec_moreK[OF _ price])
    apply (rule spec_bindK[OF take], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF build])
    subgoal for unused y
    proof -
      assume a: "split_rows P Ps (fst y) \<and> split_memory B (p + split_rate * ?M) (snd y)"
      have mem': "split_memory B (p + expand_rate * ?M) (snd y)"
        by (rule split_memory_mono[OF conjunct2[OF a]]) (use price in linarith)
      note run = restrict_rows[OF P b xs conjunct1[OF a] conjunct2[OF a] safe(2)]
      show ?thesis unfolding case_prod_unfold mop_free_def nres_bind_left_identity
        by (rule spec_postK[OF spec_weaken[OF run costmult_mono_right[OF Kexpand_parts(3)]]])
          (unfold expanded_def, rule exI[of _ "snd y"], intro conjI mem', assumption)
    qed
    done
qed

lemmas expand_piece_llvm = llvm_costed_refinement[OF
  wexpand_piece_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] expand_piece]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.expand_piece_llvm})
  then () else error "Oracle in residual expansion"
\<close>

end
