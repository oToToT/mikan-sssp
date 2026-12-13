section \<open>Clipping a split to its inherited exact domain\<close>
theory Clip_Set_W
  imports Clip_W Split_Bill_W
begin

definition wclip_set :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wouter_array \<Rightarrow> bool list
    \<Rightarrow> (wouter_array \<times> bool list,ecost) nrest" where
  "wclip_set TY xs no os ua = doN {
     mask1 \<leftarrow> wpaint TY xs True ua;
     out \<leftarrow> wclip_all TY mask1 no os;
     mask0 \<leftarrow> wpaint TY xs False mask1;
     vforget xs;
     RETURN (out,mask0) }"

sepref_register "wclip_set TYPE('l::len2)"

sepref_def wclip_set_impl is "uncurry3 (PR_CONST (wclip_set TYPE('l::len2)))"
  :: "(vs_assn TYPE('l))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wouter_array_assn TYPE('l))\<^sup>d
    *\<^sub>a (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a wouter_array_assn TYPE('l) \<times>\<^sub>a array_assn bool1_assn"
  unfolding PR_CONST_def wclip_set_def by sepref_solver

abbreviation "clip_to A os \<equiv> map (\<lambda>z. filter (\<lambda>v. v \<in> A) (snd z)) os"
abbreviation "clip_table A os \<equiv> map Some (map (Pair (0::nat)) (clip_to A os))"

lemma paint_bound:
  assumes len: "length xs < max_snat LENGTH('l::len2)" and sub: "set xs \<subseteq> {..<length ua}"
  shows "wpaint TYPE('l) xs flag ua \<le>
    SPECT (emb (\<lambda>r. r = fold (\<lambda>v a. a[v:=flag]) xs ua) (lift_acost ((3 * length xs + 1) *m Kclip)))"
proof -
  have vs: "\<forall>v\<in>set xs. v < length ua" using sub by auto
  have b: "blk_mk + for_it_cost \<le> 3 *m Kclip" by (rule le_nK[OF Kclip_parts(7)]) simp
  have x: "for_exit_cost \<le> 1 *m Kclip" by (simp only: costmult_one Kclip_parts(2))
  show ?thesis unfolding wpaint_flat by (rule wmark_simr[OF refl len vs b x, unfolded simr_def tick_simps])
qed

context band_ram
begin

lemma clip_set_spec:
  assumes ua: "cleared ua" and xs: "set xs \<subseteq> {..<N}"
    and len: "length xs < max_snat LENGTH('l::len2)" "length os < max_snat LENGTH('l)"
    and fit: "\<And>z. z \<in> set os \<Longrightarrow> length (snd z) + length (snd z) + 1 < max_snat LENGTH('l)"
    and sub: "\<And>z. z \<in> set os \<Longrightarrow> set (snd z) \<subseteq> {..<N}"
  shows "wclip_set TYPE('l) xs (length os) (map Some os) ua \<le>
    SPECT (emb (\<lambda>r. r = (clip_table (set xs) os,ua)) (lift_acost ((6*length xs + clip_charge os + 2) *m Kclip)))"
proof -
  let ?on = "fold (\<lambda>v a. a[v:=True]) xs ua"
  let ?off = "fold (\<lambda>v a. a[v:=False]) xs ?on"
  have init: "length ua = N" "\<forall>v<N. \<not> ua ! v" using ua unfolding cleared_def by blast+
  note mark = fold_mark[OF init(1) xs, of True]
  note clear = fold_mark[OF conjunct1[OF mark] xs, of False]
  have reset: "?off = ua" by (rule nth_equalityI) (use mark clear init in auto)
  have dom: "set xs \<subseteq> {..<length ua}" "set xs \<subseteq> {..<length ?on}" using init mark xs by simp_all
  have vs: "\<forall>v\<in>set (snd z). v < length ?on" if "z \<in> set os" for z using sub[OF that] mark by auto
  have eq: "filter ((!) ?on) (snd z) = filter (\<lambda>v. v \<in> set xs) (snd z)" if "z \<in> set os" for z
  proof (rule filter_cong[OF refl])
    fix v assume "v \<in> set (snd z)"
    then have v: "v < N" using sub[OF that] by auto
    show "?on ! v = (v \<in> set xs)" using mark init(2) v by simp
  qed
  have out: "map (clipped ?on) os = map (Pair (0::nat)) (clip_to (set xs) os)"
    unfolding map_map by (rule map_cong[OF refl]) (simp add: eq)
  have scan: "wclip_all TYPE('l) ?on (length os) (map Some os) \<le>
    SPECT (emb (\<lambda>r. r = map Some (map (clipped ?on) os)) (lift_acost (clip_charge os *m Kclip)))"
    by (rule clip_all_spec[where ua="?on", OF len(2) fit vs])
  show ?thesis unfolding wclip_set_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF paint_bound[OF len(1) dom(1)]], hypsubst)
     apply (rule spec_bindK[OF scan], hypsubst)
     apply (rule spec_bindK[OF paint_bound[OF len(1) dom(2)]], hypsubst)
     apply (simp only: vforget_ret_flat nres_bind_left_identity)
     apply (rule spec_retK[where n=0])
     apply (simp only: out reset)
    by linarith
qed

lemmas clip_set_llvm = llvm_costed_refinement[OF
  wclip_set_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] clip_set_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.clip_set_llvm band_ram.split_bound_llvm})
  then () else error "Oracle in row clipping or split cost"
\<close>

end
