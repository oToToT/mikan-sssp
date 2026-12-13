section \<open>Scaling input weights and decoding final distances on signed words\<close>
theory Final_Decode_W
  imports "Mikan_Scale_Step.Scale_Step_W"
begin
hide_const (open) Correctness.cost

text \<open>Flag and label arrays are separate. Tag zero represents rejected
  input, one a negative cycle, two the reserved overflow status, and three distances.\<close>

type_synonym wpub_dists = "bool list \<times> int list"
type_synonym wpub_result = "nat \<times> wpub_dists"
abbreviation "wpub_dists_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a mlab_assn TY"
abbreviation "wpub_result_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a wpub_dists_assn TY"

definition wpub_project :: "wpub_dists \<Rightarrow> nat \<Rightarrow> int option" where
  "wpub_project D i = (if fst D ! i then Some (snd D ! i) else None)"

definition wpub_observe :: "wpub_result \<Rightarrow> shortest_path_result option" where
  "wpub_observe z = (case z of (tag,ds) \<Rightarrow>
     if tag = 0 then None else if tag = 1 then Some Negative_Cycle else if tag = 2 then Some Overflow
     else Some (Distances (map (wpub_project ds) [0..<length (fst ds)])))"

type_synonym wfinish_decode_in = "int list \<times> int list \<times> int list"
type_synonym wfinish_decode_par = "nat \<times> nat \<times> int \<times> int \<times> int"
type_synonym wfinish_decode_args = "nat \<times> nat \<times> int"

abbreviation "wfinish_decode_in_assn TY \<equiv> mlab_assn TY \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a mlab_assn TY"
abbreviation "wfinish_decode_par_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a
  sint_assn' TY \<times>\<^sub>a sint_assn' TY \<times>\<^sub>a sint_assn' TY"
abbreviation "wfinish_decode_args_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a sint_assn' TY"

definition wfinish_power :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (int,ecost) nrest" where
  "wfinish_power TY e = doN { a \<leftarrow> wpub_pow2 TY e; wint a }"

definition wfinish_scaled_at :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wfinish_scaled_at TY raw a i sc = doN {
     z \<leftarrow> mop_array_nth raw i;
     ASSERT (a*z \<in> sints LENGTH('l));
     w \<leftarrow> SPECc2 ''mul'' (*) a z;
     mop_array_upd sc i w }"

definition wfinish_scaled :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> (int list,ecost) nrest" where
  "wfinish_scaled TY m raw a = doN {
     sc \<leftarrow> wmsetup_labels TY m;
     wfor TY 0 m (wfinish_scaled_at TY raw a) sc }"

definition wfinish_decode_at :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> wfinish_decode_args
    \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wfinish_decode_at TY lab q Tl p i out = (case p of (sb,sv,g) \<Rightarrow> doN {
     q0 \<leftarrow> mop_array_nth q 0;
     t0 \<leftarrow> mop_array_nth Tl 0;
     l \<leftarrow> mop_array_nth lab i;
     u \<leftarrow> mop_array_nth q i;
     t \<leftarrow> mop_array_nth Tl i;
     ASSERT (l+u \<in> sints LENGTH('l));
     d0 \<leftarrow> SPECc2 ''add'' (+) l u;
     ASSERT (d0-q0 \<in> sints LENGTH('l));
     d \<leftarrow> SPECc2 ''sub'' (-) d0 q0;
     ASSERT (sb < LENGTH('l));
     x \<leftarrow> SPECc2 ''ashr'' scale_div_pow2 d sb;
     ASSERT (t-t0 \<in> sints LENGTH('l));
     tr \<leftarrow> SPECc2 ''sub'' (-) t t0;
     ASSERT (x-tr \<in> sints LENGTH('l));
     y \<leftarrow> SPECc2 ''sub'' (-) x tr;
     ASSERT (sv < LENGTH('l));
     o0 \<leftarrow> SPECc2 ''ashr'' scale_div_pow2 y sv;
     ASSERT (g*o0 \<in> sints LENGTH('l));
     o1 \<leftarrow> SPECc2 ''mul'' (*) g o0;
     ASSERT (tr+o1 \<in> sints LENGTH('l));
     z \<leftarrow> SPECc2 ''add'' (+) tr o1;
     mop_array_upd out i z })"

definition wfinish_marks :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (bool list,ecost) nrest" where
  "wfinish_marks TY N = doN {
     marks \<leftarrow> mop_array_new bool1_assn False N;
     wfor TY 0 N (\<lambda>i mk. mop_array_upd mk i True) marks }"

definition wfinish_decode :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list
    \<Rightarrow> (wpub_dists,ecost) nrest" where
  "wfinish_decode TY N sb sv g lab q Tl = doN {
     labels \<leftarrow> wmsetup_labels TY N;
     labels' \<leftarrow> wfor TY 0 N (wfinish_decode_at TY lab q Tl (sb,sv,g)) labels;
     marks \<leftarrow> wfinish_marks TY N;
     RETURN (marks,labels') }"

sepref_register "wfinish_power TYPE('l::len2)" "wfinish_scaled_at TYPE('l::len2)" "wfinish_scaled TYPE('l::len2)"
  "wfinish_decode_at TYPE('l::len2)" "wfinish_decode TYPE('l::len2)" "wfinish_marks TYPE('l::len2)"

sepref_def wfinish_power_impl is "PR_CONST (wfinish_power TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wfinish_power_def by sepref

sepref_def wfinish_scaled_at_impl is "uncurry3 (PR_CONST (wfinish_scaled_at TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wfinish_scaled_at_def by sepref

sepref_def wfinish_scaled_impl is "uncurry2 (PR_CONST (wfinish_scaled TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
     *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wfinish_scaled_def wfor_def apply (annot_snat_const "TYPE('l)") by sepref

sepref_def wfinish_decode_at_impl is "uncurry5 (PR_CONST (wfinish_decode_at TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
      *\<^sub>a (wfinish_decode_args_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wfinish_decode_at_def apply (annot_snat_const "TYPE('l)") by sepref

sepref_def wfinish_marks_impl is "PR_CONST (wfinish_marks TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a array_assn bool1_assn"
  unfolding PR_CONST_def wfinish_marks_def wfor_def apply (annot_snat_const "TYPE('l)") by sepref

sepref_def wfinish_decode_impl is "uncurry6 (PR_CONST (wfinish_decode TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
      *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wpub_dists_assn TYPE('l)"
  unfolding PR_CONST_def wfinish_decode_def wfor_def apply (annot_snat_const "TYPE('l)") by sepref_solver

definition Kpub_finish0 :: "(char list,nat) acost" where
  "Kpub_finish0 = mop_array_nth_cost + (mop_array_upd_cost + (cost'_narray_new 1 + (for_it_cost + (for_exit_cost
     + (cost ''shl'' 1 + (cost ''mul'' 1 + (cost ''add'' 1 + (cost ''sub'' 1 + (cost ''ashr'' 1 + cost ''if'' 1)))))))))"

lemma Kpub_finish0_parts:
  "mop_array_nth_cost \<le> Kpub_finish0" "mop_array_upd_cost \<le> Kpub_finish0"
  "cost'_narray_new 1 \<le> Kpub_finish0" "for_it_cost \<le> Kpub_finish0" "for_exit_cost \<le> Kpub_finish0"
  "cost ''shl'' 1 \<le> Kpub_finish0" "cost ''mul'' 1 \<le> Kpub_finish0" "cost ''add'' 1 \<le> Kpub_finish0"
  "cost ''sub'' 1 \<le> Kpub_finish0" "cost ''ashr'' 1 \<le> Kpub_finish0" "cost ''if'' 1 \<le> Kpub_finish0"
  unfolding Kpub_finish0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_finish0: "wfR2 Kpub_finish0"
  unfolding Kpub_finish0_def for_it_cost_def for_exit_cost_def by simp

lemma wfinish_set_K:
  "i<length xs \<Longrightarrow> mop_array_upd xs i x \<le>
       SPECT (emb (\<lambda>r. r=xs[i:=x]) (lift_acost (1 *m Kpub_finish0)))"
  by (rule spec_oneK[OF array_upd_spec Kpub_finish0_parts(2)])

lemma wfinish_setup_K:
  "wmsetup_labels TYPE('l::len2) n \<le> SPECT
       (emb (\<lambda>r. r=replicate n 0) (lift_acost ((n+1) *m Kpub_finish0)))"
  by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kpub_finish0_parts(3)]])

lemma wfinish_power_K:
  assumes F: "e<LENGTH('l::len2)" "2^e < max_snat LENGTH('l)"
  shows "wfinish_power TYPE('l) e \<le> SPECT
       (emb (\<lambda>r. r=(2::int)^e) (lift_acost (1 *m Kpub_finish0)))"
proof -
  have P: "wpub_pow2 TYPE('l) e \<le> SPECT (emb (\<lambda>r. r=2^e) (lift_acost (1 *m Kpub_finish0)))"
    unfolding wpub_pow2_def
    apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF F])
    using specc2_K[OF Kpub_finish0_parts(6), of "(<<)" "1::nat" e]
    by (simp only: wpub_shift_one)
  have X: "wfinish_power TYPE('l) e \<le> SPECT
      (emb (\<lambda>r. r=(2::int)^e) (lift_acost ((1+0) *m Kpub_finish0)))"
    unfolding wfinish_power_def
    apply (rule spec_bindK[OF P], hypsubst)
    unfolding wint_def by (rule spec_retK) simp
  show ?thesis by (rule X[unfolded add_0_right])
qed

lemma wfinish_map_loop_K:
  fixes f :: "nat \<Rightarrow> 'a list \<Rightarrow> ('a list,ecost) nrest" and F :: "nat \<Rightarrow> 'a"
  assumes n: "n < max_snat LENGTH('l::len2)"
    and A: "\<And>i a. i<n \<Longrightarrow> length a=n \<Longrightarrow>
       f i a \<le> SPECT (emb (\<lambda>r. r=a[i:=F i]) (lift_acost (k *m Kpub_finish0)))"
  shows "wfor TYPE('l) 0 n f (replicate n z) \<le> SPECT
        (emb (\<lambda>r. r=map F [0..<n]) (lift_acost (((k+1)*n+1) *m Kpub_finish0)))"
proof -
  let ?K = Kpub_finish0
  let ?I = "\<lambda>i a. length a = n \<and> (\<forall>j<i. a!j=F j)"
  have L: "wfor TYPE('l) 0 n f (replicate n z) \<le> SPECT
     (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_.k+1) [0..<n])+1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. k *m ?K"])
    show "?I 0 (replicate n z)" by simp
    show "wfR2 (k *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kpub_finish0])
    show "for_exit_cost \<le> ?K" by (rule Kpub_finish0_parts(5))
    show "k *m ?K + for_it_cost \<le> (k+1) *m ?K" unfolding costmult_add_left costmult_one
      by (rule acost_add_mono_nat[OF acost_le_refl Kpub_finish0_parts(4)])
    fix i a assume i: "0\<le>i" "i<n" and I: "?I i a"
    have len: "length a=n" using I by simp
    show "f i a \<le> SPECT (emb (?I (Suc i)) (lift_acost (k *m ?K)))"
      by (rule spec_postK[OF A[OF i(2) len]]) (use I i in \<open>auto simp: nth_list_update less_Suc_eq\<close>)
  qed
  have Q: "wfor TYPE('l) 0 n f (replicate n z) \<le> SPECT
    (emb (\<lambda>r. r=map F [0..<n]) (lift_acost ((sum_list (map (\<lambda>_. k+1) [0..<n])+1) *m ?K)))"
    by (rule spec_postK[OF L]) (intro nth_equalityI, simp_all)
  show ?thesis using Q by (simp add: sum_list_triv mult.commute)
qed

lemma wfinish_scaled_at_K:
  assumes i: "i<length raw" "i<length sc" and S: "a*(raw!i) \<in> sints LENGTH('l::len2)"
  shows "wfinish_scaled_at TYPE('l) raw a i sc \<le> SPECT
       (emb (\<lambda>r. r=sc[i:=a*(raw!i)]) (lift_acost (3 *m Kpub_finish0)))"
proof -
  have X: "wfinish_scaled_at TYPE('l) raw a i sc \<le> SPECT
       (emb (\<lambda>r. r=sc[i:=a*(raw!i)]) (lift_acost ((1+(1+1)) *m Kpub_finish0)))"
    unfolding wfinish_scaled_at_def
    apply (rule spec_bindK[OF nth_K[OF i(1) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF S])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(7)]], hypsubst)
    by (rule wfinish_set_K[OF i(2)])
  have E: "1+(1+1) = (3::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed

lemma wfinish_scaled_K:
  assumes M: "m < max_snat LENGTH('l::len2)" "m=length raw"
    and F: "\<And>z. z\<in>set raw \<Longrightarrow> a*z \<in> sints LENGTH('l)"
  shows "wfinish_scaled TYPE('l) m raw a \<le> SPECT
      (emb (\<lambda>r. r=map ((*) a) raw) (lift_acost ((5 * m+2) *m Kpub_finish0)))"
proof -
  let ?K = Kpub_finish0
  have L: "wfor TYPE('l) 0 m (wfinish_scaled_at TYPE('l) raw a) (replicate m 0) \<le> SPECT
      (emb (\<lambda>r. r=map (\<lambda>i. a*(raw!i)) [0..<m]) (lift_acost (((3+1) * m+1) *m ?K)))"
  proof (rule wfinish_map_loop_K[OF M(1)])
    fix i :: nat and sc :: "int list"
    assume i: "i<m" and s: "length sc=m"
    have I: "i<length raw" "i<length sc" using i s M by simp_all
    show "wfinish_scaled_at TYPE('l) raw a i sc \<le> SPECT
        (emb (\<lambda>r. r=sc[i:=a*(raw!i)]) (lift_acost (3 *m ?K)))"
      by (rule wfinish_scaled_at_K[OF I F[OF nth_mem[OF I(1)]]])
  qed
  have E: "map (\<lambda>i. a*(raw!i)) [0..<m] = map ((*) a) raw"
    unfolding M(2) by (rule nth_equalityI) simp_all
  have X: "wfinish_scaled TYPE('l) m raw a \<le> SPECT
        (emb (\<lambda>r. r=map ((*) a) raw) (lift_acost (((m+1)+((3+1) * m+1)) *m ?K)))"
    unfolding wfinish_scaled_def by (rule spec_bindK[OF wfinish_setup_K]) (simp only: L[unfolded E])
  have U: "(m+1)+((3+1) * m+1) = 5 * m+2" by presburger
  show ?thesis by (rule X[unfolded U])
qed

definition wfinish_decoded :: "wfinish_decode_in \<Rightarrow> wfinish_decode_par \<Rightarrow> nat \<Rightarrow> int" where
  "wfinish_decoded dat p i = (case dat of (lab,q,Tl) \<Rightarrow> case p of (sb,sv,g,q0,t0) \<Rightarrow>
     let tr = Tl!i-t0; d = lab!i+q!i-q0; y = scale_div_pow2 d sb - tr
     in tr + g * scale_div_pow2 y sv)"

definition wfinish_decode_fit :: "'l::len2 itself \<Rightarrow> wfinish_decode_in \<Rightarrow>
  wfinish_decode_par \<Rightarrow> nat \<Rightarrow> bool" where
  "wfinish_decode_fit TY dat p i \<longleftrightarrow> (case dat of (lab,q,Tl) \<Rightarrow> case p of (sb,sv,g,q0,t0) \<Rightarrow>
     let tr = Tl!i-t0; d0 = lab!i+q!i; d=d0-q0; y=scale_div_pow2 d sb - tr;
         x=g*scale_div_pow2 y sv; S=sints LENGTH('l)
     in i<length lab \<and> i<length q \<and> i<length Tl \<and> sb<LENGTH('l) \<and> sv<LENGTH('l) \<and>
        d0\<in>S \<and> d\<in>S \<and> tr\<in>S \<and> y\<in>S \<and> x\<in>S \<and> tr+x\<in>S)"

lemma wfinish_decode_at_K:
  assumes F: "wfinish_decode_fit TYPE('l::len2) (lab,q,Tl) (sb,sv,g,q!0,Tl!0) i" and i: "i<length out"
  shows "wfinish_decode_at TYPE('l) lab q Tl (sb,sv,g) i out \<le> SPECT
    (emb (\<lambda>r. r=out[i:=wfinish_decoded (lab,q,Tl) (sb,sv,g,q!0,Tl!0) i]) (lift_acost (14 *m Kpub_finish0)))"
proof -
  let ?q0 = "q!0"
  let ?t0 = "Tl!0"
  let ?K = Kpub_finish0
  let ?tr = "Tl!i-?t0"
  let ?sum_lq = "lab!i+q!i"
  let ?d = "?sum_lq-?q0"
  let ?y = "scale_div_pow2 ?d sb - ?tr"
  let ?x = "g*scale_div_pow2 ?y sv"
  let ?S = "sints LENGTH('l)"
  have U: "i<length lab" "i<length q" "i<length Tl" "sb<LENGTH('l)" "sv<LENGTH('l)"
      "?sum_lq\<in>?S" "?d\<in>?S" "?tr\<in>?S" "?y\<in>?S" "?x\<in>?S" "?tr+?x\<in>?S"
    using F unfolding wfinish_decode_fit_def prod.case Let_def by simp_all
  have M: "0<length q" "0<length Tl" using U(2,3) by presburger+
  have X: "wfinish_decode_at TYPE('l) lab q Tl (sb,sv,g) i out \<le> SPECT
    (emb (\<lambda>r. r=out[i:=wfinish_decoded (lab,q,Tl) (sb,sv,g,q!0,Tl!0) i])
      (lift_acost ((1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+1))))))))))))) *m ?K)))"
    unfolding wfinish_decode_at_def prod.case wfinish_decoded_def Let_def
    apply (rule spec_bindK[OF nth_K[OF M(1) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF M(2) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF U(1) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF U(2) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF U(3) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF U(6)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(8)]], hypsubst)
    apply (rule spec_assertK[OF U(7)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(9)]], hypsubst)
    apply (rule spec_assertK[OF U(4)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(10)]], hypsubst)
    apply (rule spec_assertK[OF U(8)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(9)]], hypsubst)
    apply (rule spec_assertK[OF U(9)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(9)]], hypsubst)
    apply (rule spec_assertK[OF U(5)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(10)]], hypsubst)
    apply (rule spec_assertK[OF U(10)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(7)]], hypsubst)
    apply (rule spec_assertK[OF U(11)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(8)]], hypsubst)
    by (rule wfinish_set_K[OF i])
  have E: "1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+1)))))))))))) = (14::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed

lemma wfinish_decode_K:
  assumes N: "N < max_snat LENGTH('l::len2)" "0<length q" "0<length Tl"
    and F: "\<And>i. i<N \<Longrightarrow> wfinish_decode_fit TYPE('l) (lab,q,Tl) (sb,sv,g,q!0,Tl!0) i"
  shows "wfinish_decode TYPE('l) N sb sv g lab q Tl \<le> SPECT
    (emb (\<lambda>r. r=(replicate N True,map (wfinish_decoded (lab,q,Tl) (sb,sv,g,q!0,Tl!0)) [0..<N]))
      (lift_acost ((19*N+4) *m Kpub_finish0)))"
proof -
  let ?K = Kpub_finish0
  let ?dat = "(lab,q,Tl)"
  let ?p = "(sb,sv,g,q!0,Tl!0)"
  let ?F = "wfinish_decoded ?dat ?p"
  let ?goal = "\<lambda>r. r=(replicate N True,map ?F [0..<N])"
  have A: "mop_array_new bool1_assn False N \<le> SPECT
      (emb (\<lambda>r. r=replicate N False) (lift_acost ((N+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_finish0_parts(3)]])
  have L: "wfor TYPE('l) 0 N (wfinish_decode_at TYPE('l) lab q Tl (sb,sv,g)) (replicate N 0) \<le> SPECT
     (emb (\<lambda>r. r=map ?F [0..<N]) (lift_acost (((14+1)*N+1) *m ?K)))"
    by (rule wfinish_map_loop_K[OF N(1)]) (rule wfinish_decode_at_K[OF F], assumption, simp)
  have B: "wfor TYPE('l) 0 N (\<lambda>i mk. mop_array_upd mk i True) (replicate N False) \<le> SPECT
     (emb (\<lambda>r. r=map (\<lambda>_.True) [0..<N]) (lift_acost (((1+1)*N+1) *m ?K)))"
    by (rule wfinish_map_loop_K[OF N(1)]) (rule wfinish_set_K, simp)
  have E: "map (\<lambda>_.True) [0..<N] = replicate N True" by (rule nth_equalityI) simp_all
  have MB: "wfinish_marks TYPE('l) N \<le> SPECT (emb (\<lambda>r. r=replicate N True)
    (lift_acost (((N+1)+((1+1)*N+1)) *m ?K)))"
    unfolding wfinish_marks_def by (rule spec_bindK[OF A]) (simp only: B[unfolded E])
  have X: "wfinish_decode TYPE('l) N sb sv g lab q Tl \<le> SPECT
     (emb ?goal (lift_acost (((N+1)+(((14+1)*N+1)+(((N+1)+((1+1)*N+1))+0))) *m ?K)))"
    unfolding wfinish_decode_def prod.case
    apply (rule spec_bindK[OF wfinish_setup_K], hypsubst)
    apply (rule spec_bindK[OF L], hypsubst)
    apply (rule spec_bindK[OF MB], hypsubst)
    by (rule spec_retK, rule refl)
  have U: "(N+1)+(((14+1)*N+1)+(((N+1)+((1+1)*N+1))+0)) = 19*N+4"
    by presburger
  show ?thesis by (rule X[unfolded U])
qed

definition wscale_ge_at ::
  "int list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> (bool,ecost) nrest" where
  "wscale_ge_at xs lo i ok = doN {
     x \<leftarrow> mop_array_nth xs i;
     ge \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) lo x;
     SPECc2 ''and'' (\<and>) ok ge }"

definition wscale_ge ::
  "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> (bool,ecost) nrest" where
  "wscale_ge TY m xs lo = wfor TY 0 m (wscale_ge_at xs lo) True"

sepref_register wscale_ge_at "wscale_ge TYPE('l::len2)"

sepref_def wscale_ge_at_impl is "uncurry3 (PR_CONST wscale_ge_at)"
  :: "(mlab_assn TYPE('l::len2))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wscale_ge_at_def
  by sepref

sepref_def wscale_ge_impl is "uncurry2 (PR_CONST (wscale_ge TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
    *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wscale_ge_def wscale_ge_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kscale_ge :: "(char list,nat) acost" where
  "Kscale_ge = mop_array_nth_cost + (cost ''icmp_sle'' 1 +
    (cost ''and'' 1 + (for_it_cost + for_exit_cost)))"

lemma Kscale_ge_parts:
  "mop_array_nth_cost \<le> Kscale_ge" "cost ''icmp_sle'' 1 \<le> Kscale_ge"
  "cost ''and'' 1 \<le> Kscale_ge" "for_it_cost \<le> Kscale_ge" "for_exit_cost \<le> Kscale_ge"
  unfolding Kscale_ge_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_ge: "wfR2 Kscale_ge"
  unfolding Kscale_ge_def for_it_cost_def for_exit_cost_def by simp

lemma wscale_ge_at_spec:
  assumes "i < length xs"
  shows "wscale_ge_at xs lo i ok \<le> SPECT
    (emb (\<lambda>r. r = (ok \<and> lo \<le> xs ! i)) (lift_acost (3 *m Kscale_ge)))"
proof -
  have E: "(3::nat) = 1+(1+1)" by presburger
  show ?thesis unfolding wscale_ge_at_def E
    apply (rule spec_bindK[OF nth_K[OF assms Kscale_ge_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_ge_parts(2)]], hypsubst)
    by (rule specc2_K[OF Kscale_ge_parts(3)])
qed
lemma wscale_ge_spec:
  assumes M: "m < max_snat LENGTH('l::len2)" and len: "length xs = m"
  shows "wscale_ge TYPE('l) m xs lo \<le> SPECT
    (emb (\<lambda>r. r=list_all (\<lambda>x. lo \<le> x) xs) (lift_acost ((4 * m + 1) *m Kscale_ge)))"
proof -
  let ?K = Kscale_ge
  let ?I = "\<lambda>i b. b = list_all (\<lambda>x. lo \<le> x) (take i xs)"
  have L: "wfor TYPE('l) 0 m (wscale_ge_at xs lo) True \<le> SPECT
      (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 4::nat) [0..<m])+1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le M, where I="?I" and C="\<lambda>_. 3 *m ?K"])
    show "?I 0 True" by simp
    show "wfR2 (3 *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kscale_ge])
    show "for_exit_cost \<le> ?K" by (rule Kscale_ge_parts(5))
    have "3 *m ?K + for_it_cost \<le> 3 *m ?K + 1 *m ?K"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kscale_ge_parts(4))
    then show "3 *m ?K + for_it_cost \<le> 4 *m ?K" unfolding costmult_add_left[symmetric] by simp
    fix i b assume z: "0 \<le> i" "i < m" "?I i b"
    have J: "i < length xs" using z(2) len by simp
    have G: "?I (Suc i) (b \<and> lo \<le> xs ! i)"
      using z(3) unfolding take_Suc_conv_app_nth[OF J] by simp
    show "wscale_ge_at xs lo i b \<le> SPECT (emb (?I (Suc i)) (lift_acost (3 *m ?K)))"
      by (rule spec_postK[OF wscale_ge_at_spec[OF J]]) (hypsubst, rule G)
  qed
  show ?thesis unfolding wscale_ge_def using L len by (simp add: sum_list_triv mult.commute)
qed

definition wpub_finish_rel :: "nat \<Rightarrow> wpub_result \<Rightarrow> shortest_path_result \<Rightarrow> bool" where
  "wpub_finish_rel N r v \<longleftrightarrow> wpub_observe r = Some v \<and>
     (fst r=1 \<or> fst r=3) \<and> (fst r=3 \<longrightarrow> length (fst (snd r))=N \<and> length (snd (snd r))=N)"

lemma wpub_finish_rel_negative:
  "wpub_finish_rel N (1,a,b) Negative_Cycle"
  unfolding wpub_finish_rel_def wpub_observe_def by simp

lemma wpub_finish_rel_finite:
  "wpub_finish_rel N (3,replicate N True,map F [0..<N])
    (Distances (map (\<lambda>i. Some (F i)) [0..<N]))"
proof -
  have E: "wpub_project (replicate N True,map F [0..<N]) i = Some (F i)" if "i<N" for i
    using that by (simp add: wpub_project_def)
  have P: "map (wpub_project (replicate N True,map F [0..<N])) [0..<N] = map (\<lambda>i. Some (F i)) [0..<N]"
    by (rule map_cong[OF refl]) (simp add: E)
  show ?thesis unfolding wpub_finish_rel_def wpub_observe_def by (simp add: P)
qed

end
