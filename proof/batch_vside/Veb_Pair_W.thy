section \<open>Running the two directions at the same budget\<close>
theory Veb_Pair_W
  imports Veb_Side_W
begin

type_synonym vdecision = "wtr \<times> vworkspace"
abbreviation "vdecision_assn TY \<equiv> wtr_assn TY \<times>\<^sub>a vworkspace_assn TY"

definition wvattempt :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> bool list \<Rightarrow> bool list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vworkspace \<Rightarrow> (vdecision,ecost) nrest" where
  "wvattempt TY cfg f g ua wa T s bud X = doN {
     (p1,z1,X) \<leftarrow> wvside TY cfg f ua T s bud X;
     (p2,z2,X) \<leftarrow> wvside TY cfg g wa T s bud X;
     y \<leftarrow> wearly z1 p1 z2 p2;
     RETURN (y,X) }"

sepref_register "wvattempt TYPE('l::len2)"
sepref_def wvattempt_impl is "uncurry8 (PR_CONST (wvattempt TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vdecision_assn TYPE('l)"
  unfolding PR_CONST_def wvattempt_def
  by sepref_solver

context local_grid_ram
begin

definition pair_post where
  "pair_post P t U W s bud result \<longleftrightarrow> (case result of (x,Y) \<Rightarrow>
     vdecision_ok P bud (vattempt P U W s bud) x \<and> vq_local m (t+2) Y)"

lemma decide_pair:
  assumes p: "vside_post P t True U s bud (p1,z1,X)"
    and q: "vside_post P (Suc t) False W s bud (p2,z2,Y)"
  shows "doN { y \<leftarrow> wearly z1 p1 z2 p2; RETURN (y,Y) }
    \<le> side_spec (pair_post P t U W s bud) (1+0)"
proof -
  have tt: "t+2 = Suc (Suc t)" by arith
  note left = p[unfolded vside_post_def prod.case]
  note right = q[unfolded vside_post_def prod.case]
  note choose = cap_decide_spec[OF conjunct1[OF left] conjunct1[OF right]]
  show ?thesis
    apply (rule spec_bindK[OF spec_oneK[OF choose Kvside_ops(3)]])
    apply (rule spec_retK)
    by (simp only: pair_post_def prod.case tt
        conjunct2[OF right] simp_thms)
qed

abbreviation "side_rate bud \<equiv> 3722*b*(bud+1)+1+(106*bud+113)"
abbreviation "pair_rate bud \<equiv> side_rate bud+(side_rate bud+(1+0))"

theorem wvattempt_spec:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U \<inter> W"
    and ua: "marked ua = U" "length ua = N" and wa: "marked wa = W" "length wa = N"
    and bud: "bud \<le> G.vol P" and epoch: "t+2 < max_snat LENGTH('l)" and ok: "vq_local m t X"
  shows "wvattempt TYPE('l) side_params (side_row True) (side_row False) ua wa (G.vol P) s bud X
      \<le> side_spec (pair_post P t U W s bud) (pair_rate bud)"
proof -
  have time: "t+1 < max_snat LENGTH('l)" "Suc t+1 < max_snat LENGTH('l)" using epoch by arith+
  note left = wvside_spec[OF P U(1) IntD1[OF s] ua bud time(1) ok, where out=True]
  note right = wvside_spec[OF P U(2) IntD2[OF s] wa bud time(2), where out=False]
  show ?thesis unfolding wvattempt_def
    apply (rule spec_bindK[OF left])
    subgoal premises x for x
    proof -
      obtain p z Y where px: "x=(p,z,Y)" by (cases x)
      note one = x[unfolded px]
      note mem = conjunct2[OF one[unfolded vside_post_def prod.case]]
      show ?thesis unfolding px prod.case
        apply (rule spec_bindK[OF right[OF mem]])
        subgoal for y by (cases y, simp only: prod.case, rule decide_pair[OF one], assumption)
        done
    qed
    done
qed

lemmas wvattempt_llvm =
  llvm_costed_refinement[OF wvattempt_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvattempt_spec]

end

end
