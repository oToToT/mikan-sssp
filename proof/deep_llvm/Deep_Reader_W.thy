section \<open>A timed scan of a wide cut in LLVM\<close>
theory Deep_Reader_W
  imports "Mikan_Deep_RAM.Deep_Reader" "Mikan_Word_Ops.Bucket_W"
begin

definition wwide_read :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wrs,ecost) nrest" where
  "wwide_read TY mass pts btab L T G n D S w = doN {
     ASSERT (8 < max_snat LENGTH('l) \<and> T+1 < max_snat LENGTH('l) \<and> 8*(T+1) < max_snat LENGTH('l));
     top \<leftarrow> SPECc2 ''add'' (+) T 1;
     H \<leftarrow> SPECc2 ''mul'' (*) 8 top;
     wrread TY mass pts btab L T H G n D S w False 0 }"

sepref_register "wwide_read TYPE('l::len2)"

sepref_def wwide_read_impl is "uncurry9 (PR_CONST (wwide_read TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wrs_assn TYPE('l)"
  unfolding PR_CONST_def wwide_read_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kwide_read :: "(char list,nat) acost" where
  "Kwide_read = Kd + (cost ''add'' 1 + cost ''mul'' 1)"

lemma wfR2_Kwide_read: "wfR2 Kwide_read"
  unfolding Kwide_read_def Kd_def Kc_def using wfR2_Kp by simp

context rreader
begin

lemma wwide_read_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rconst B" and bt: "T < length btab"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and H: "8*(T+1) \<le> B" and fL: "24*L < max_snat LENGTH('l)"
  shows "simr (\<lambda>x z. z = zab x) Kwide_read rwide_read
    (wwide_read TYPE('l) mass pts btab L T G n D S w)"
proof -
  note F = fit_facts[OF fit]
  have TB: "T \<le> B" using C unfolding rconst_def by blast
  have BM: "B < max_snat LENGTH('l)" using F(1) by linarith
  have eight: "8 < max_snat LENGTH('l)" using F(4) by linarith
  have top: "T+1 < max_snat LENGTH('l)" using F(1) TB by linarith
  have guard: "8*(T+1) < max_snat LENGTH('l)" by (rule le_less_trans[OF H BM])
  have K: "cost ''add'' 1 \<le> Kwide_read" "cost ''mul'' 1 \<le> Kwide_read" "Kd \<le> Kwide_read"
    unfolding Kwide_read_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  note R = simr_mono[OF wrread_simr[OF P V C bt fit H fL, of False 0] K(3)]
  show ?thesis
    unfolding simr_def wwide_read_def rwide_read_def tick_simps
    apply (rule spec_assertK[OF conjI[OF eight conjI[OF top guard]]])
    apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(2)]], hypsubst)
    by (rule R[unfolded simr_def if_False])
qed

lemmas wwide_read_bound =
  simb_budget[OF wwide_read_simr[unfolded simr_simb] rwide_read_time]

lemmas wwide_read_bound_llvm =
  llvm_costed_refinement[OF wwide_read_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wwide_read_bound[unfolded simb_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms rreader.wwide_read_bound_llvm wfR2_Kwide_read})
  then () else error "Unexpected oracle in the LLVM scan of a wide cut"
\<close>

end
