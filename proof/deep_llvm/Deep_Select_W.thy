section \<open>Testing and reading a stored center in LLVM\<close>
theory Deep_Select_W
  imports Deep_Reader_W "Mikan_Deep_RAM.Deep_Select"
begin

definition wwide_select :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wrs,ecost) nrest" where
  "wwide_select TY mass pts btab L T G n D S w fuel = doN {
     ASSERT (0 < fuel);
     cap \<leftarrow> SPECc2 ''udiv'' (div) T fuel;
     (i,weight) \<leftarrow> wadv TY mass pts 0 (0,0);
     skip \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) weight cap;
     MIf skip (RETURN (False,False,0,0,0,0)) (wwide_read TY mass pts btab L T G n D S w) }"

sepref_register "wwide_select TYPE('l::len2)"

sepref_def wwide_select_impl is "uncurry10 (PR_CONST (wwide_select TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wrs_assn TYPE('l)"
  unfolding PR_CONST_def wwide_select_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kwide_select :: "(char list,nat) acost" where
  "Kwide_select = Kwide_read + Ka + cost ''udiv'' 1 + cost ''icmp_sle'' 1 + cost ''if'' 1"

lemma wfR2_Kwide_select: "wfR2 Kwide_select"
  unfolding Kwide_select_def using wfR2_Kwide_read wfR2_Ka by simp

context rreader
begin

lemma wwide_select_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rconst B" and bt: "T < length btab"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and H: "8*(T+1) \<le> B" and fL: "24*L < max_snat LENGTH('l)" and fuel: "0 < fuel"
  shows "simr (\<lambda>x z. z = zab x) Kwide_select (rwide_select fuel)
    (wwide_select TYPE('l) mass pts btab L T G n D S w fuel)"
proof -
  have bounds: "q \<le> B" "vol_pts mass ps \<le> B" using C unfolding rconst_def by blast+
  have BM: "B < max_snat LENGTH('l)" using fit_facts(1)[OF fit] by linarith
  have K: "Kwide_read \<le> Kwide_select" "Ka \<le> Kwide_select" "cost ''udiv'' 1 \<le> Kwide_select"
      "cost ''icmp_sle'' 1 \<le> Kwide_select" "cost ''if'' 1 \<le> Kwide_select"
    unfolding Kwide_select_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  note A = simr_mono[OF wadv0_simr[OF P V bounds BM, of 0] K(2), unfolded simr_def]
  note R = simr_mono[OF wwide_read_simr[OF P V C bt fit H fL] K(1), unfolded simr_def]
  let ?skip = "snd (tval (adv mass ps 0 (0,0))) \<le> T div fuel"
  have branch: "1 + ttime (if ?skip then tret RMore else rwide_read) =
     ttime (if ?skip then tret RMore else rwide_read) + 1" by simp
  show ?thesis
    unfolding simr_def wwide_select_def rwide_select_def tick_simps branch
    apply (rule spec_assertK[OF fuel])
    apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (simp only: case_prod_beta)
    apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
    apply (rule mif_K[OF _ _ K(5)])
    subgoal by (rule spec_retK) (simp add: zab_def)
    subgoal using R by simp
    done
qed

lemmas wwide_select_bound =
  simb_budget[OF wwide_select_simr[unfolded simr_simb] rwide_select_time]

lemmas wwide_select_bound_llvm =
  llvm_costed_refinement[OF wwide_select_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wwide_select_bound[unfolded simb_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms rreader.wwide_select_bound_llvm wfR2_Kwide_select})
  then () else error "Unexpected oracle in the timed selection of a wide cut"
\<close>

end
