section \<open>Returning the chosen cut and its end mass\<close>
theory Nested_Rank_W
  imports Nested_Prefix Nested_Loop_W
begin

definition wnested_shell :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wmid,ecost) nrest" where
  "wnested_shell TY mass pts bt L T G g D S k = doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l) \<and> 4*G < max_snat LENGTH('l)
       \<and> 4*G*k < max_snat LENGTH('l) \<and> 4*G*k+G < max_snat LENGTH('l) \<and> 3*G < max_snat LENGTH('l)
       \<and> 4*G*k+3*G < max_snat LENGTH('l));
     g4 \<leftarrow> SPECc2 ''mul'' (*) 4 G;
     m \<leftarrow> SPECc2 ''mul'' (*) g4 k;
     a \<leftarrow> SPECc2 ''add'' (+) m G;
     g3 \<leftarrow> SPECc2 ''mul'' (*) 3 G;
     e \<leftarrow> SPECc2 ''add'' (+) m g3;
     x \<leftarrow> wnext4 TY mass pts D S g a empty4;
     wmid_loop TY mass pts bt L T g e D S (a,False,x) }"

sepref_register "wnested_shell TYPE('l::len2)"
sepref_def wnested_shell_impl is "uncurry9 (PR_CONST (wnested_shell TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wmid_assn TYPE('l)"
  unfolding PR_CONST_def wnested_shell_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context cap_word_reader
begin

lemma nested_shell:
  assumes k: "k < n" and g: "0 < g" "g \<le> G"
  shows "wnested_shell TYPE('l) mass pts bt L T G g D S k \<le>
    capped_word (mid_result g (4*G*k+G) (4*G*k+3*G)) (24*q+74*G+27)"
proof -
  let ?a = "4*G*k+G" and ?e = "4*G*k+3*G"
  have ae: "?a \<le> ?e" by simp
  have ule: "4*G*Suc k \<le> 4*G*n" by (rule mult_le_mono2[OF Suc_leI[OF k]])
  have ag: "?a+g \<le> 4*G*n" and eg: "?e+g \<le> 4*G*n" using ule g(2) unfolding mult_Suc_right by arith+
  have eb: "?e < max_snat LENGTH('l)" using seek_bounds(2)[OF eg] by arith
  have total: "a \<le> b \<Longrightarrow> b \<le> 4*q \<Longrightarrow>
        1+(1+(1+(1+(1+(6*a+19+(37*(?e-?a)+6*(b-a)+3)))))) \<le> 24*q+74*G+27" for a b :: nat
    by arith
  show ?thesis unfolding wnested_shell_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use eb step_bounds(2)[OF k] fits(4) in arith)
     apply (rule spec_bindK[OF cpass_mul], hypsubst)+
     apply (rule spec_bindK[OF cpass_add], hypsubst)
     apply (rule spec_bindK[OF cpass_mul], hypsubst)
     apply (rule spec_bindK[OF cpass_add], hypsubst)
     apply (rule spec_bindK[OF next4_first[OF g(1) ag]], hypsubst)
     apply (rule mid_bound[OF g eg ae])
    by (rule total[OF visits_mono[OF ae] visits_bound])
qed

end

definition wnested_finish :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> wps \<Rightarrow> (wbatch_answer,ecost) nrest" where
  "wnested_finish TY mass pts bt L T H G D S stop ik x = (case x of (k,p,s,hit) \<Rightarrow>
    MIf hit (doN {
       ASSERT (8 < max_snat LENGTH('l) \<and> H+7 < max_snat LENGTH('l) \<and> 4 < max_snat LENGTH('l)
         \<and> k+1 < max_snat LENGTH('l) \<and> 4*G < max_snat LENGTH('l) \<and> 4*G*(k+1) < max_snat LENGTH('l));
       j \<leftarrow> SPECc2 ''add'' (+) k 1;
       g4 \<leftarrow> SPECc2 ''mul'' (*) 4 G;
       endp \<leftarrow> SPECc2 ''mul'' (*) g4 j;
       e \<leftarrow> wrad TY D S endp;
       le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) ik e;
       cut \<leftarrow> SPECc2 ''and'' (\<and>) stop le;
       h \<leftarrow> SPECc2 ''add'' (+) H 7;
       t \<leftarrow> wdivz h 8;
       heavy \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) t s;
       MIf heavy (RETURN (cut,True,k,0,s)) (doN {
         g \<leftarrow> wdivz L G;
         (i,found,u) \<leftarrow> wnested_shell TY mass pts bt L T G g D S k;
         MIf found (RETURN (cut,False,k,i,s)) (RETURN (True,False,0,0,0)) }) })
      (RETURN (True,False,0,0,0)))"

definition wnested_rank :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> (wbatch_answer,ecost) nrest" where
  "wnested_rank TY mass pts bt L T H G n D S stop ik = doN {
    ASSERT (2 < max_snat LENGTH('l) \<and> 2*L < max_snat LENGTH('l));
    l2 \<leftarrow> SPECc2 ''mul'' (*) 2 L;
    (p,s) \<leftarrow> wadv TY mass pts 0 (0,0);
    result \<leftarrow> wcapped_loop TY mass pts bt l2 T H G n D S (0,p,s,False);
    wnested_finish TY mass pts bt L T H G D S stop ik result }"

sepref_register "wnested_finish TYPE('l::len2)" "wnested_rank TYPE('l::len2)"

sepref_def wnested_finish_impl is "uncurry11 (PR_CONST (wnested_finish TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wps_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wbatch_answer_assn TYPE('l)"
  unfolding PR_CONST_def wnested_finish_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wnested_rank_impl is "uncurry11 (PR_CONST (wnested_rank TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wbatch_answer_assn TYPE('l)"
  unfolding PR_CONST_def wnested_rank_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context cap_word_reader
begin

abbreviation "nested_find \<equiv> List.find (\<lambda>k. cap_heavy (2*T+1) k \<or> capped_block (2*L) T G wt k) [0..<n]"
abbreviation "nested_found \<equiv> (case nested_find of None \<Rightarrow> cap_start n | Some k \<Rightarrow> cap_found k)"
abbreviation "nested_mid g k \<equiv> mid_find g (4*G*k+G) (4*G*k+3*G)"
abbreviation "nested_stop stop ik \<equiv> if stop then Some (int ik) else None"
abbreviation "blocked k stop ik \<equiv> stop \<and> ik \<le> rad (cap_index (Suc k))"
abbreviation "last_wt k \<equiv> wt (cap_index (Suc k))"

lemma rank_equation:
  "nested_rank g (nested_stop stop ik) =
   (case nested_find of None \<Rightarrow> None | Some k \<Rightarrow>
     if blocked k stop ik then None
     else if cap_heavy (2*T+1) k then Some (Heavy_Block k,last_wt k)
     else map_option (\<lambda>i. (Light_Cut k i,last_wt k)) (nested_mid g k))"
proof -
  have pick: "nested_pick L T G g wt (\<lambda>z. T < 4*z) n = Option.bind nested_find
     (\<lambda>k. if cap_heavy (2*T+1) k then Some (Heavy_Block k) else map_option (Light_Cut k) (nested_mid g k))"
    by (simp only: nested_pick_def batch_heavy_test)
  show ?thesis
  proof (cases nested_find)
    case None then show ?thesis unfolding nested_rank_def pick by simp
  next
    case (Some k)
    show ?thesis unfolding nested_rank_def pick Some by (cases "nested_mid g k"; cases stop) (simp_all add: inc_le_def block_end_def block_of_def split: if_splits)
  qed
qed

lemma nested_finish:
  assumes h: "2*T+1+7 < max_snat LENGTH('l)" and g: "0 < g" "g \<le> G" "L div G = g"
  shows "wnested_finish TYPE('l) mass pts bt L T (2*T+1) G D S stop ik nested_found \<le>
    capped_spec (\<lambda>x. batch_rank_abs x = nested_rank g (nested_stop stop ik)) (24*q+74*G+40)"
proof (cases nested_find)
  case None
  show ?thesis unfolding rank_equation None option.case wnested_finish_def prod.case
    apply (rule spec_moreK, rule cpass_if[where n=0])
      apply blast
     apply (rule spec_retK, simp add: batch_rank_abs_def)
    by arith
next
  case (Some k)
  have kn: "k < n" using Some by (auto simp: find_Some_iff)
  note b = step_bounds[OF kn]
  have j: "k+1 = Suc k" by simp
  show ?thesis unfolding rank_equation Some option.case wnested_finish_def prod.case
    apply (rule spec_moreK, rule cpass_if)
      apply (rule spec_assertK, use fits(4) h b in arith)
      apply (rule spec_bindK[OF cpass_add], hypsubst)
      apply (rule spec_bindK[OF cpass_mul], hypsubst)+
      apply (rule spec_bindK[OF cpass_rad[OF b(4)]], hypsubst, simp only: j)
      apply (rule spec_bindK[OF cpass_cmp], hypsubst)
      apply (rule spec_bindK[OF cpass_and], hypsubst)
      apply (rule spec_bindK[OF cpass_add], hypsubst)
      apply (rule spec_bindK[OF cpass_div], hypsubst)
      apply (rule spec_bindK[OF cpass_cmp], hypsubst)
      apply (rule cpass_if)
       apply (rule spec_retK, simp add: batch_rank_abs_def)
      apply (rule spec_bindK[OF cpass_div], hypsubst, simp only: g(3))
      apply (rule spec_bindK[OF nested_shell[OF kn g(1,2)], where b="0+1"], hypsubst)
      apply (cases "nested_mid g k")
       apply (simp only: option.case prod.case option.map if_False)
       apply (rule cpass_if[where n=0], blast, rule spec_retK, simp add: batch_rank_abs_def)
      apply (simp only: option.case prod.case option.map if_False)
      apply (rule cpass_if[where n=0], rule spec_retK, simp add: batch_rank_abs_def, blast)
     apply blast
    by arith
qed

lemma nested_rank_spec:
  assumes h: "2*T+1 \<le> B" and l: "48*L < max_snat LENGTH('l)"
    and g: "0 < g" "g \<le> G" "L div G = g"
  shows "wnested_rank TYPE('l) mass pts bt L T (2*T+1) G n D S stop ik \<le>
    capped_spec (\<lambda>x. batch_rank_abs x = nested_rank g (nested_stop stop ik)) (60*q+74*G+71)"
proof -
  have dbl: "24*(2*L) < max_snat LENGTH('l)" using l by simp
  interpret A: cap_word_reader mass ps bt "2*L" T G n D S w "TYPE('l)" pts B
    by unfold_locales (rule btab records indices bounds table fit dbl, assumption?)+
  have hh: "2*T+1+7 < max_snat LENGTH('l)" using h fits(1) by arith
  have start: "(0,cnt ps 0,prefix_weight mass ps 0,False) = cap_start 0" by simp
  show ?thesis unfolding wnested_rank_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use fits(4) l in arith)
     apply (rule spec_bindK[OF cpass_mul], hypsubst)
     apply (rule spec_bindK[OF first_scan], hypsubst, simp only: prod.case start)
     apply (rule spec_bindK[OF A.loop_bound[OF hh zero_le]], hypsubst)
     apply (rule nested_finish[OF hh g])
    by arith
qed

lemmas wnested_rank_llvm =
  llvm_costed_refinement[OF wnested_rank_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] nested_rank_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms cap_word_reader.wnested_rank_llvm rreader.nested_rank_prefix
     separate_grids.seed_shells}) then () else error "Unexpected oracle in the two-width reader"
\<close>

end
