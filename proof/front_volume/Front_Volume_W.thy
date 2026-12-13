section \<open>Input weight, row degrees and total volume\<close>
theory Front_Volume_W
  imports "Mikan_Front_Cert.Front_Cert_W"
begin
hide_const (open) Correctness.cost

section \<open>Largest negated input weight\<close>

definition wpub_nat :: "int \<Rightarrow> (nat,ecost) nrest" where
  "wpub_nat x = doN { ASSERT (0 \<le> x); RETURN (nat x) }"

lemma wpub_nat_hfref[sepref_fr_rules]:
  "(\<lambda>x. return x,wpub_nat) \<in> (sint_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding wpub_nat_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def snat_rel_def snat.rel_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_def snat_invar_def word_msb_sint sep_algebra_simps)
  unfolding ENTAILS_def by (subst sep_conj_commute) (rule entails_intro_GC)

definition wpub_weight_at :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (int,ecost) nrest" where
  "wpub_weight_at TY ws i acc = doN {
     x \<leftarrow> mop_array_nth ws i;
     neg \<leftarrow> SPECc2 ''icmp_slt'' (<) x (0::int);
     MIf neg
       (doN { ASSERT (- x \<in> sints LENGTH('l));
          p \<leftarrow> SPECc2 ''sub'' (-) (0::int) x;
          large \<leftarrow> SPECc2 ''icmp_slt'' (<) acc p;
          MIf large (RETURN p) (RETURN acc) })
       (RETURN acc) }"

definition wpub_weight :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (nat,ecost) nrest" where
  "wpub_weight TY m ws = doN {
     acc \<leftarrow> wfor TY 0 m (wpub_weight_at TY ws) (1::int);
     wpub_nat acc }"

sepref_register wpub_nat "wpub_weight_at TYPE('l::len2)" "wpub_weight TYPE('l::len2)"

sepref_def wpub_weight_at_impl is "uncurry2 (PR_CONST (wpub_weight_at TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_weight_at_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wpub_weight_impl is "uncurry (PR_CONST (wpub_weight TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_weight_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

definition Kpub_weight :: "(char list,nat) acost" where
  "Kpub_weight = mop_array_nth_cost + (cost ''icmp_slt'' 1 + (cost ''if'' 1 +
     (cost ''sub'' 1 + (for_it_cost + for_exit_cost))))"

lemma Kpub_weight_parts:
  "mop_array_nth_cost \<le> Kpub_weight" "cost ''icmp_slt'' 1 \<le> Kpub_weight"
  "cost ''if'' 1 \<le> Kpub_weight" "cost ''sub'' 1 \<le> Kpub_weight"
  "for_it_cost \<le> Kpub_weight" "for_exit_cost \<le> Kpub_weight"
  unfolding Kpub_weight_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_weight: "wfR2 Kpub_weight"
  unfolding Kpub_weight_def for_it_cost_def for_exit_cost_def by simp

lemma wpub_weight_at_spec:
  assumes i: "i < length ws" and a: "1 \<le> acc"
    and fit: "ws ! i < 0 \<Longrightarrow> - (ws ! i) \<in> sints LENGTH('l::len2)"
  shows "wpub_weight_at TYPE('l) ws i acc \<le> SPECT
    (emb (\<lambda>r. r = max (- (ws ! i)) acc) (lift_acost (6 *m Kpub_weight)))"
proof -
  let ?C = Kpub_weight
  let ?x = "ws ! i"
  let ?P = "\<lambda>r. r = max (- ?x) acc"
  have M: "MIf (acc < -?x) (RETURNT (-?x)) (RETURNT acc) \<le>
      SPECT (emb ?P (lift_acost ((0+1) *m ?C)))"
    by (rule mif_K[OF _ _ Kpub_weight_parts(3)]; rule spec_retK; simp)

  have H: "(doN { ASSERT (-?x \<in> sints LENGTH('l));
         p \<leftarrow> SPECc2 ''sub'' (-) (0::int) ?x;
         large \<leftarrow> SPECc2 ''icmp_slt'' (<) acc p;
         MIf large (RETURN p) (RETURN acc) })
      \<le> SPECT (emb ?P (lift_acost ((1+(1+(0+1))) *m ?C)))"
    if neg: "?x < 0"
    apply (rule spec_assertK[OF fit[OF neg]])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_weight_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpub_weight_parts(2)]], hypsubst)
    using M by simp
  have F: "wpub_weight_at TYPE('l) ws i acc \<le> SPECT
      (emb ?P (lift_acost ((1+(1+((1+(1+(0+1)))+1))) *m ?C)))"
    unfolding wpub_weight_at_def
    apply (rule spec_bindK[OF nth_K[OF i Kpub_weight_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpub_weight_parts(2)]], hypsubst)
    apply (rule mif_K[OF H _ Kpub_weight_parts(3)])
    apply assumption
    by (rule spec_retK, rule sym, rule max_absorb2) (use a in linarith)
  have E: "1+(1+((1+(1+(0+1)))+1)) = (6::nat)" by presburger
  show ?thesis using F unfolding E .
qed

lemma wpub_weight_int_max:
  "max (-z) (int m) = int (max (nat (-z)) m)"
proof -
  have "int (max (nat (-z)) m) = max (max (-z) 0) (int m)"
    by (simp add: of_nat_max)
  also have "\<dots> = max (-z) (int m)" by (simp add: max.assoc)
  finally show ?thesis by (rule sym)
qed

lemma wpub_weight_simr:
  assumes m: "m = length cs" "m < max_snat LENGTH('l::len2)"
    and fit: "\<And>z. z \<in> set (weights cs) \<Longrightarrow> z < 0 \<Longrightarrow> -z \<in> sints LENGTH('l)"
  shows "simr (=) (3 *m Kpub_weight) (tweight cs) (wpub_weight TYPE('l) m (weights cs))"
proof (rule simrI)
  let ?C = Kpub_weight
  let ?ws = "weights cs"
  let ?f = "\<lambda>z m. max (nat (-z)) m"
  let ?I = "\<lambda>i r. r = int (fold ?f (take i ?ws) 1)"
  have len: "length ?ws = m" using m(1) by simp
  have W: "wfor TYPE('l) 0 m (wpub_weight_at TYPE('l) ?ws) 1 \<le>
    SPECT (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 7::nat) [0..<m])+1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. 6 *m ?C"])
    show "?I 0 1" by simp
    show "wfR2 (6 *m ?C)" for i by (rule wfR2_costmult[OF wfR2_Kpub_weight])
    show "for_exit_cost \<le> ?C" by (rule Kpub_weight_parts(6))
    have "6 *m ?C + for_it_cost \<le> 6 *m ?C + 1 *m ?C"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kpub_weight_parts(5))
    then show "6 *m ?C + for_it_cost \<le> 7 *m ?C" unfolding costmult_add_left[symmetric] by simp
  next
    fix i acc assume z: "0 \<le> i" "i < m" "?I i acc"
    have idx: "i < length ?ws" using z(2) len by simp
    have pos: "1 \<le> acc" using fold_max_ge[of 1 "\<lambda>z. nat (-z)" "take i ?ws"] z(3) by simp
    have v: "\<And>y. y = max (- (?ws ! i)) acc \<Longrightarrow> ?I (Suc i) y"
      using z(3) unfolding take_Suc_conv_app_nth[OF idx] fold_append by (simp add: wpub_weight_int_max)
    show "wpub_weight_at TYPE('l) ?ws i acc \<le> SPECT (emb (?I (Suc i)) (lift_acost (6 *m ?C)))"
      by (rule spec_postK[OF wpub_weight_at_spec[OF idx pos fit[OF nth_mem[OF idx]]] v])
  qed
  have valW: "fold ?f ?ws 1 = weight_bound cs"
  proof -
    have "weight_bound cs = Max (set (1 # map (\<lambda>z. nat (-z)) ?ws))"
      by (simp add: weight_bound_def)
    also have "\<dots> = fold max (map (\<lambda>z. nat (-z)) ?ws) 1"
      by (rule Max.set_eq_fold)
    also have "\<dots> = fold ?f ?ws 1" by (simp only: fold_map comp_def)
    finally show ?thesis by (rule sym)
  qed
  have C: "wfor TYPE('l) 0 m (wpub_weight_at TYPE('l) ?ws) 1 \<le>
       SPECT (emb (\<lambda>r. r = int (weight_bound cs)) (lift_acost ((7 * m+1) *m ?C)))"
  proof -
    have T: "take m ?ws = ?ws" using len by simp
    have S: "sum_list (map (\<lambda>_. 7::nat) [0..<m])+1 = 7 * m+1"
      by (simp add: sum_list_triv mult.commute)
    show ?thesis using W unfolding S T valW .
  qed
  have e: "7 * m+1 = (7 * m+1)+0" by simp
  show "wpub_weight TYPE('l) m ?ws \<le> SPECT
      (emb (\<lambda>r. r = tval (tweight cs)) (lift_acost ((7 * m+1) *m ?C)))"
    unfolding tweight_eq tick_simps wpub_weight_def
    apply (subst e, rule spec_bindK[OF C], hypsubst)
    unfolding wpub_nat_def
    by (rule spec_assertK, simp, rule spec_retK) simp
  show "(7 * m+1) *m ?C \<le> ttime (tweight cs) *m (3 *m ?C)"
    unfolding tweight_eq tick_simps costmult_assoc
    by (rule costmult_mono_left) (use m(1) in simp)
qed

lemmas wpub_weight_llvm =
  llvm_costed_refinement[OF wpub_weight_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_weight_simr[unfolded simr_def]]

lemmas [public_word_checks] =
  wpub_weight_simr wpub_weight_llvm

section \<open>Mass and volume of the compact CSR graph\<close>

type_synonym wpub_volume = "nat list \<times> nat"
abbreviation "wpub_volume_assn TY \<equiv> mnat_assn TY \<times>\<^sub>a snat_assn' TY"

definition wpub_mass :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "wpub_mass sf sb i = Suc (sf ! Suc i - sf ! i + (sb ! Suc i - sb ! i))"

definition wpub_vol_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> wpub_volume \<Rightarrow> (wpub_volume,ecost) nrest" where
  "wpub_vol_at TY sf sb i st = (case st of (ms,v) \<Rightarrow> doN {
      ASSERT (i+1 < max_snat LENGTH('l));
      j \<leftarrow> SPECc2 ''add'' (+) i 1;
      fa \<leftarrow> mop_array_nth sf i;
      fb \<leftarrow> mop_array_nth sf j;
      ba \<leftarrow> mop_array_nth sb i;
      bb \<leftarrow> mop_array_nth sb j;
      ASSERT (fa \<le> fb \<and> ba \<le> bb);
      df \<leftarrow> SPECc2 ''sub'' (-) fb fa;
      db \<leftarrow> SPECc2 ''sub'' (-) bb ba;
      ASSERT (df+db < max_snat LENGTH('l));
      d \<leftarrow> SPECc2 ''add'' (+) df db;
      ASSERT (d+1 < max_snat LENGTH('l));
      m \<leftarrow> SPECc2 ''add'' (+) d 1;
      ASSERT (v+m < max_snat LENGTH('l));
      sum \<leftarrow> SPECc2 ''add'' (+) v m;
      ms \<leftarrow> mop_array_upd ms i m;
      RETURN (ms,sum) })"

definition wpub_vol :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (wpub_volume,ecost) nrest" where
  "wpub_vol TY n sf sb = doN {
      a \<leftarrow> mop_array_new (snat_assn' TY) (0::nat) n;
      wfor TY 0 n (wpub_vol_at TY sf sb) (a,0) }"

sepref_register "wpub_vol_at TYPE('l::len2)" "wpub_vol TYPE('l::len2)"

sepref_def wpub_vol_at_impl is "uncurry3 (PR_CONST (wpub_vol_at TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wpub_volume_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpub_volume_assn TYPE('l)"
  unfolding PR_CONST_def wpub_vol_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_vol_impl is "uncurry2 (PR_CONST (wpub_vol TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wpub_volume_assn TYPE('l)"
  unfolding PR_CONST_def wpub_vol_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_vol :: "(char list,nat) acost" where
  "Kpub_vol = cost ''add'' 1 + (cost ''sub'' 1 + (mop_array_nth_cost + (mop_array_upd_cost
      + (cost'_narray_new 1 + (for_it_cost + for_exit_cost)))) )"

lemma Kpub_vol_parts:
  "cost ''add'' 1 \<le> Kpub_vol" "cost ''sub'' 1 \<le> Kpub_vol" "mop_array_nth_cost \<le> Kpub_vol"
  "mop_array_upd_cost \<le> Kpub_vol" "cost'_narray_new 1 \<le> Kpub_vol"
  "for_it_cost \<le> Kpub_vol" "for_exit_cost \<le> Kpub_vol"
  unfolding Kpub_vol_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_vol: "wfR2 Kpub_vol"
  unfolding Kpub_vol_def for_it_cost_def for_exit_cost_def by simp

lemma wpub_vol_at_spec:
  assumes I: "i < length ms" "Suc i < length sf" "Suc i < length sb"
    and row: "sf ! i \<le> sf ! Suc i" "sb ! i \<le> sb ! Suc i"
    and W: "Suc i < max_snat LENGTH('l::len2)" "v + wpub_mass sf sb i < max_snat LENGTH('l)"
  shows "wpub_vol_at TYPE('l) sf sb i (ms,v) \<le> SPECT
    (emb (\<lambda>r. r = (ms[i:=wpub_mass sf sb i],v+wpub_mass sf sb i))
      (lift_acost (11 *m Kpub_vol)))"
proof -
  let ?K = Kpub_vol
  let ?m = "wpub_mass sf sb i"
  let ?d = "sf ! Suc i - sf ! i + (sb ! Suc i - sb ! i)"
  note ADD = specc2_K[OF Kpub_vol_parts(1)]
  note SUB = specc2_K[OF Kpub_vol_parts(2)]
  note READ = nth_K[OF _ Kpub_vol_parts(3)]
  have Ii: "i < length sf" "i < length sb" using I(2,3) by simp_all
  have dm: "?d + 1 = ?m" by (simp add: wpub_mass_def)
  have fit: "?d < max_snat LENGTH('l)" "?m < max_snat LENGTH('l)" using W(2) dm by presburger+
  have U: "mop_array_upd ms i ?m \<le> SPECT (emb (\<lambda>r. r = ms[i:=?m]) (lift_acost (1 *m ?K)))"
    by (rule spec_oneK[OF array_upd_spec[OF I(1)] Kpub_vol_parts(4)])
  have e: "(11::nat) = 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))" by simp
  show ?thesis unfolding wpub_vol_at_def prod.case e
    apply (rule spec_assertK[where \<phi>="i+1 < max_snat LENGTH('l)"], use W(1) in simp)
    apply (rule spec_bindK[OF ADD], hypsubst)
    apply (rule spec_bindK[OF READ[OF Ii(1)]], hypsubst)
    apply (rule spec_bindK[OF READ[OF I(2)[unfolded Suc_eq_plus1]]], hypsubst)
    apply (rule spec_bindK[OF READ[OF Ii(2)]], hypsubst)
    apply (rule spec_bindK[OF READ[OF I(3)[unfolded Suc_eq_plus1]]], hypsubst)
    apply (rule spec_assertK, use row in simp)
    apply (rule spec_bindK[OF SUB], hypsubst)
    apply (rule spec_bindK[OF SUB], hypsubst)
    apply (rule spec_assertK, use fit in simp)
    apply (rule spec_bindK[OF ADD], hypsubst)
    apply (rule spec_assertK, use fit dm in simp)
    apply (rule spec_bindK[OF ADD], hypsubst)
    apply (rule spec_assertK, use W(2) dm in simp)
    apply (rule spec_bindK[OF ADD], hypsubst)
    apply (simp only: Suc_eq_plus1[symmetric] wpub_mass_def[symmetric])
    apply (rule spec_bindK[OF U], hypsubst)
    by (rule spec_retK[where n=0]) (simp add: wpub_mass_def)
qed

definition tvol :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list \<times> nat) tick" where
  "tvol n sf sb = (let ms = map (wpub_mass sf sb) [0..<n] in step (5*n+2) (ms,sum_list ms))"

lemma tpub_vol_array:
  "tval (tvol n sf sb) = (map (wpub_mass sf sb) [0..<n],sum_list (map (wpub_mass sf sb) [0..<n]))"
  by (simp only: tvol_def Let_def tick_simps)

lemma tpub_vol_time: "ttime (tvol n sf sb) = 5*n+2"
  by (simp only: tvol_def Let_def tick_simps)

theorem wpub_vol_simr:
  assumes N: "n < max_snat LENGTH('l::len2)"
    and R: "sorted sf" "sorted sb" "length sf = Suc n" "length sb = Suc n"
    and V: "snd (tval (tvol n sf sb)) < max_snat LENGTH('l)"
  shows "simr (=) (3 *m Kpub_vol) (tvol n sf sb) (wpub_vol TYPE('l) n sf sb)"
proof -
  let ?K = Kpub_vol
  let ?m = "wpub_mass sf sb"
  let ?p = "\<lambda>i. map ?m [0..<i]"
  let ?I = "\<lambda>i q. q = (?p i @ replicate (n-i) 0,sum_list (?p i))"
  let ?A = "replicate n (0::nat)"
  have L: "wfor TYPE('l) 0 n (wpub_vol_at TYPE('l) sf sb) (?A,0) \<le> SPECT
      (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 12::nat) [0..<n]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le N, where I="?I" and C="\<lambda>_. 11 *m ?K"])
    show "?I 0 (?A,0)" by simp
    show "wfR2 (11 *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kpub_vol])
    show "for_exit_cost \<le> ?K" by (rule Kpub_vol_parts(7))
    have "11 *m ?K + for_it_cost \<le> (11 *m ?K) + (1 *m ?K)"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kpub_vol_parts(6))
    then show "11 *m ?K + for_it_cost \<le> 12 *m ?K" unfolding costmult_add_left[symmetric] by simp
    fix i q assume i: "0 \<le> i" "i < n" and Q: "?I i q"
    let ?ms = "?p i @ replicate (n-i) 0"
    let ?v = "sum_list (?p i)"
    let ?j = "Suc i"
    have M: "i < length ?ms" using i by simp
    have n1: "?j \<le> n" using i by simp
    have r: "?j < length sf" "?j < length sb" using n1 R(3,4) by simp_all
    have less: "?j < max_snat LENGTH('l)" by (rule le_less_trans[OF n1 N])
    have ord: "sf ! i \<le> sf ! ?j" "sb ! i \<le> sb ! ?j"
      using r by (intro sorted_nth_mono[OF R(1)] sorted_nth_mono[OF R(2)]; simp)+
    have U: "[0..<n] = [0..<?j] @ [?j..<n]"
      using upt_add_eq_append[of 0 ?j "n - ?j"] n1 by simp
    have stk: "?p ?j = ?p i @ [?m i]" by (simp add: upt_Suc_append)
    have eq: "sum_list (?p n) = (?v + ?m i) + sum_list (map ?m [?j..<n])"
      by (subst U) (simp add: stk)
    have big: "?v + ?m i < max_snat LENGTH('l)" using V unfolding tpub_vol_array snd_conv eq by presburger
    have d: "n-i = Suc (n-Suc i)" using i by presburger
    have up: "?ms[i:=?m i] = ?p ?j @ replicate (n-?j) 0"
      unfolding d replicate_Suc stk by (simp add: list_update_append)
    have I': "?I ?j (?ms[i:=?m i],?v+?m i)" by (simp only: stk sum_list_append sum_list.Cons sum_list.Nil add_0_right up)
    show "wpub_vol_at TYPE('l) sf sb i q \<le> SPECT (emb (?I ?j) (lift_acost (11 *m ?K)))"
      unfolding Q
      by (rule spec_postK[OF wpub_vol_at_spec[OF M r ord less big]]) (hypsubst, rule I')
  qed
  have B: "mop_array_new (snat_assn' TYPE('l)) (0::nat) n \<le> SPECT
      (emb (\<lambda>r. r=?A) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_vol_parts(5)]])
  have X: "wpub_vol TYPE('l) n sf sb \<le> SPECT
      (emb (\<lambda>r. r=tval (tvol n sf sb)) (lift_acost (((n+1)+(12*n+1)) *m ?K)))"
    unfolding wpub_vol_def apply (rule spec_bindK[OF B], hypsubst)
    using L by (simp add: tpub_vol_array sum_list_triv mult.commute)
  show ?thesis unfolding simr_def costmult_assoc tpub_vol_time
    by (rule spec_moreK[OF X]) presburger
qed

lemmas wpub_vol_llvm =
  llvm_costed_refinement[OF wpub_vol_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_vol_simr[unfolded simr_def]]

lemma wfR2_wpub_vol: "wfR2 (3 *m Kpub_vol)"
  by (rule wfR2_costmult[OF wfR2_Kpub_vol])

lemmas [public_word_checks] =
  tpub_vol_array tpub_vol_time wpub_vol_simr wpub_vol_llvm wfR2_wpub_vol

end
