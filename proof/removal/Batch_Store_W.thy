section \<open>Saving a light cut for the wide merges\<close>
theory Batch_Store_W
  imports Paired_Storage_W
begin

text \<open>Keep each trace in its direction's buffer. The two buffers
  preserve chronological order. A single logical list of cuts suffices
  to describe both arrays, even when the direction changes.\<close>

type_synonym wcollected = "bool list \<times> nat \<times> wcut_buffer \<times> wcut_buffer"
abbreviation "wcollected_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a snat_assn' TY
    \<times>\<^sub>a wcut_buffer_assn TY \<times>\<^sub>a wcut_buffer_assn TY"

definition wapply_cut :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> wstored \<Rightarrow> wcollected
    \<Rightarrow> (wcollected,ecost) nrest" where
  "wapply_cut TY N mass z state = (case state of (ua,T,ls,rs) \<Rightarrow> case z of (out,pts,(a,b,p,q),mid) \<Rightarrow> doN {
     (mask,total) \<leftarrow> wunmark TY N mass pts a ua T;
     MIf out (doN {
        left \<leftarrow> wstore_cut TY (out,pts,(a,b,p,q),mid) ls;
        RETURN (mask,total,left,rs) }) (doN {
        right \<leftarrow> wstore_cut TY (out,pts,(a,b,p,q),mid) rs;
        RETURN (mask,total,ls,right) }) })"

sepref_register "wapply_cut TYPE('l::len2)"

sepref_def wapply_cut_impl is "uncurry3 (PR_CONST (wapply_cut TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wstored_assn TYPE('l))\<^sup>d
      *\<^sub>a (wcollected_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wcollected_assn TYPE('l)"
  unfolding PR_CONST_def wapply_cut_def by sepref_solver

abbreviation "cuts_in out ts \<equiv> filter (\<lambda>t. fst t = out) ts"

context band_ram
begin

definition stored_cut :: "nat set \<Rightarrow> nat wide_cut \<Rightarrow> wstored \<Rightarrow> bool" where
  "stored_cut U z t \<longleftrightarrow> fst t = fst (snd (snd z)) \<and> trace_on U (map hrec (fst (snd t))) \<and>
     length (fst (snd t)) \<le> 16 * G.vol (U - after_wide_cut U (Some z)) \<and>
     (\<forall>mid. rcut (cutab (peel_of mid t)) =
        (U - after_wide_cut U (Some z),batch_pad U z,batch_band U (cut_width mid) z))"

lemma offset_cut:
  assumes side: "rabs (map hrec ps) (zab (f,h,a,j,p,q)) = Side_Light A B C"
  shows "rcut (cutab (out,ps,a,j,p,q)) = (A,B,C)"
  using side by (cases f; cases h; simp add: rabs_def zab_def cutab_def rslice_def)

lemma stored_view:
  assumes view: "visit_view_ok U S ans (True,out,pts,qs,(f,h,a,j,p,q),(f',h',a',j',p',q'))"
  shows "qs = [] \<and> (\<exists>z. ans = Some z \<and> stored_cut U z (out,pts,(a,j,p,q),(a',j',p',q')))"
proof -
  obtain z where tr: "trace_on U (map hrec pts)" "qs=[]" and ans: "ans = Some z"
    and dir: "fst (snd (snd z)) = out"
    and cost: "length pts \<le> 16 * G.vol (U - after_wide_cut U (Some z))"
    and cl: "rabs (map hrec pts) (zab (f,h,a,j,p,q)) = wide_sides U z (cut_width False)"
    and ci: "rabs (map hrec pts) (zab (f',h',a',j',p',q')) = wide_sides U z (cut_width True)"
    using view unfolding visit_view_ok_def prod.case if_True by blast
  show ?thesis unfolding stored_cut_def fst_conv snd_conv
    apply (intro conjI tr exI[of _ z] ans dir[symmetric] cost allI)
    subgoal for mid by (cases mid; simp only: peel_of_def prod.case if_True if_False offset_cut[OF cl] offset_cut[OF ci])
    done
qed

lemma stored_good:
  assumes t: "stored_cut U z t" and sub: "U \<subseteq> X"
  shows "rgood X (cutab (peel_of mid t))"
proof -
  obtain out pts v u where eq: "t=(out,pts,v,u)" by (cases t)
  obtain i j p q where a: "(if mid then u else v) = (i,j,p,q)" by (cases "if mid then u else v")
  show ?thesis using t sub unfolding eq stored_cut_def trace_on_def peel_of_def prod.case a cutab_def rgood_def
    by (simp only: prod.case fst_conv snd_conv rtrial.case) blast
qed

definition collected :: "nat \<Rightarrow> nat set \<Rightarrow> wstored list \<Rightarrow> wcollected \<Rightarrow> bool" where
  "collected n U ts y \<longleftrightarrow> (case y of (ua,T,ls,rs) \<Rightarrow>
    wide_mask U ua \<and> T = G.vol U \<and> ls = cut_buffer n (cuts_in True ts) \<and> rs = cut_buffer n (cuts_in False ts))"

lemma apply_cut:
  assumes U: "U \<subseteq> V" and st: "collected n U ts y" and t: "stored_cut U z t"
    and space: "length ts < n" and ml: "length mass = N"
    and fit: "N < max_snat LENGTH('l::len2)" "n < max_snat LENGTH('l)"
  shows "wapply_cut TYPE('l) N mass t y \<le>
    SPECT (emb (collected n (after_wide_cut U (Some z)) (ts@[t]))
      (lift_acost ((G.vol (U - after_wide_cut U (Some z)) + 6) *m Kwide_pass)))"
proof -
  let ?R = "after_wide_cut U (Some z)"
  let ?M = "G.vol (U-?R)"
  obtain ua where mask: "wide_mask U ua" and y: "y = (ua,G.vol U,cut_buffer n (cuts_in True ts),cut_buffer n (cuts_in False ts))"
    using st unfolding collected_def by (cases y) auto
  obtain out pts off u1 u2 u3 u4 where tmp: "t = (out,pts,off,u1,u2,u3,u4)" by (cases t)
  obtain a j p q where val: "off=(a,j,p,q)" by (cases off)
  note eq = tmp[unfolded val]
  have pts: "trace_on U (map hrec pts)" and core: "set (map snd (take a (map hrec pts))) = U - ?R"
    using t[unfolded eq stored_cut_def] spec[OF conjunct2[OF conjunct2[OF conjunct2[OF t[unfolded eq stored_cut_def]]]], of False]
    by (simp_all add: peel_of_def cutab_def rslice_def)
  note unmark = unmark_volume[OF U pts ml mask fit(1) core after_wide_sub]
  have cap: "length (cuts_in side ts) < n" for side by (rule le_less_trans[OF length_filter_le space])
  note save = wstore_cut_spec[OF cap fit(2)]
  have m: "?M + 6 = ?M + 3 + ((1+(1+0)+0)+1)" by arith
  show ?thesis unfolding wapply_cut_def eq y prod.case m
    apply (rule spec_bindK[OF spec_weaken[OF unmark costmult_mono_right[OF pass_costs(2)]]])
    apply (simp only: case_prod_unfold)
    apply (rule mif_K[OF _ _ pass_costs(3)])
    apply (rule spec_bindK[OF save], hypsubst, rule spec_retK)
    subgoal by (simp add: wide_remaining_def collected_def)
    apply (rule spec_bindK[OF save], hypsubst, rule spec_retK)
    by (simp add: wide_remaining_def collected_def)
qed

lemmas wapply_cut_llvm =
  llvm_costed_refinement[OF wapply_cut_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] apply_cut]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wapply_cut_llvm band_ram.stored_view band_ram.stored_good})
  then () else error "Unexpected oracle in saving a wide cut"
\<close>
end
