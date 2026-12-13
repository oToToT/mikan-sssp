section \<open>A single pass over the edge list to find a valid bit shift\<close>
theory Front_Cert_W
  imports "Mikan_Front_Trim.Front_Trim_W"
begin
hide_const (open) Correctness.cost

section \<open>Public certificate scan over the flat row-ordered arcs\<close>

type_synonym wcert_st = "nat \<times> bool list \<times> int list"
type_synonym wcert_loop_st = "nat \<times> wcert_st"

abbreviation "wcert_st_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a mlab_assn TY"
abbreviation "wcert_loop_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a wcert_st_assn TY"

definition wcert_at :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> wcert_loop_st
    \<Rightarrow> (wcert_loop_st,ecost) nrest" where
  "wcert_at TY b es s = (case s of (i,h,sn,ta) \<Rightarrow> doN {
    (u,v,z) \<leftarrow> mop_array_nth es i;
    sn' \<leftarrow> mop_array_upd sn u True;
    seen \<leftarrow> mop_array_nth sn' v;
    a \<leftarrow> mop_array_nth ta u;
    s' \<leftarrow> MIf seen
       (doN { c \<leftarrow> mop_array_nth ta v;
              h' \<leftarrow> wcert_trim TY h z a c;
              RETURN (h',sn',ta) })
       (doN { sn'' \<leftarrow> mop_array_upd sn' v True;
              r \<leftarrow> wcert_residue TY b z a;
              ta' \<leftarrow> mop_array_upd ta v r;
              RETURN (h,sn'',ta') });
    ASSERT (i+1 < max_snat LENGTH('l));
    j \<leftarrow> SPECc2 ''add'' (+) i 1;
    RETURN (j,s') })"

definition wcert_go :: "nat \<Rightarrow> wcert_loop_st \<Rightarrow> (bool,ecost) nrest" where
  "wcert_go m s = (case s of (i,h,sn,ta) \<Rightarrow> doN {
    left \<leftarrow> SPECc2 ''icmp_slt'' (<) i m;
    live \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 h;
    SPECc2 ''and'' (\<and>) left live })"

definition wcert_scan :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> wcert_st
    \<Rightarrow> (wcert_st,ecost) nrest" where
  "wcert_scan TY b m es s = doN {
    (_,out) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (wcert_go m) (wcert_at TY b es) (0,s);
    RETURN out }"

definition wpub_cert :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
    \<Rightarrow> (wcert_st,ecost) nrest" where
  "wpub_cert TY n h m es = doN {
    sn0 \<leftarrow> mop_array_new bool1_assn False n;
    sn \<leftarrow> mop_array_upd sn0 0 True;
    ta \<leftarrow> wmsetup_labels TY n;
    wcert_scan TY h m es (h,sn,ta) }"

sepref_register wcert_go "wcert_at TYPE('l::len2)" "wcert_scan TYPE('l::len2)" "wpub_cert TYPE('l::len2)"

sepref_def wcert_go_impl is "uncurry wcert_go"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wcert_loop_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wcert_go_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wcert_at_impl is "uncurry2 (PR_CONST (wcert_at TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k *\<^sub>a (wcert_loop_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wcert_loop_assn TYPE('l)"
  unfolding PR_CONST_def wcert_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wcert_scan_impl is "uncurry3 (PR_CONST (wcert_scan TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k
       *\<^sub>a (wcert_st_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wcert_st_assn TYPE('l)"
  unfolding PR_CONST_def wcert_scan_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_cert_impl is "uncurry3 (PR_CONST (wpub_cert TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wcert_st_assn TYPE('l)"
  unfolding PR_CONST_def wpub_cert_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_cert :: "(char list,nat) acost" where
  "Kpub_cert = mop_array_nth_cost + (mop_array_upd_cost + (cost'_narray_new 1 +
     (cost ''icmp_slt'' 1 + Kcert_trim)))"

lemma Kpub_cert_parts:
  "mop_array_nth_cost \<le> Kpub_cert" "mop_array_upd_cost \<le> Kpub_cert"
  "cost'_narray_new 1 \<le> Kpub_cert" "cost ''icmp_slt'' 1 \<le> Kpub_cert"
  "Kcert_trim \<le> Kpub_cert"
  unfolding Kpub_cert_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemmas Kpub_cert_prim =
  Kcert_trim_parts[THEN acost_le_trans_nat[OF _ Kpub_cert_parts(5)]]

lemma wfR2_Kpub_cert: "wfR2 Kpub_cert"
  unfolding Kpub_cert_def using wfR2_Kcert_trim by simp

lemma wcert_set_K:
  "j < length A \<Longrightarrow> mop_array_upd A j x \<le> SPECT
    (emb (\<lambda>r. r = A[j := x]) (lift_acost (1 *m Kpub_cert)))"
  by (rule spec_oneK[OF array_upd_spec Kpub_cert_parts(2)])

definition wcert_model_at :: "nat \<Rightarrow> arc \<Rightarrow> wcert_st \<Rightarrow> wcert_st" where
  "wcert_model_at b e s = (case (e,s) of ((u,v,z),(h,sn,ta)) \<Rightarrow>
    let sn' = sn[u:=True] in
      if sn' ! v then (fst (trim_bits h (z + ta ! u - ta ! v)),sn',ta)
      else (h,sn'[v:=True],ta[v:=take_bit b (z + ta ! u)]))"

lemma wcert_model_bounds:
  "fst (wcert_model_at b e s) \<le> fst s"
  "length (fst (snd (wcert_model_at b e s))) = length (fst (snd s))"
  "length (snd (snd (wcert_model_at b e s))) = length (snd (snd s))"
proof -
  obtain u v z h sn ta where E: "e = (u,v,z)" "s = (h,sn,ta)" by (cases e; cases s) auto
  have F: "fst (trim_bits h (z + ta ! u - ta ! v)) \<le> h"
    using trim_bits_spec[OF prod.collapse[symmetric]] by blast
  show "fst (wcert_model_at b e s) \<le> fst s" unfolding wcert_model_at_def E using F by (simp add: Let_def)
  show "length (fst (snd (wcert_model_at b e s))) = length (fst (snd s))"
    unfolding wcert_model_at_def E by (simp add: Let_def)
  show "length (snd (snd (wcert_model_at b e s))) = length (snd (snd s))"
    unfolding wcert_model_at_def E by (simp add: Let_def)
qed

lemma wcert_counted_at:
  assumes "0 < fst s"
  shows "tval (tscan b (e#es) (fst s) (fst (snd s)) (snd (snd s))) =
    tval (tscan b es (fst (wcert_model_at b e s))
      (fst (snd (wcert_model_at b e s))) (snd (snd (wcert_model_at b e s))))"
    "ttime (tscan b (e#es) (fst s) (fst (snd s)) (snd (snd s))) =
     (3 * (fst s - fst (wcert_model_at b e s)) + 11)
       + ttime (tscan b es (fst (wcert_model_at b e s)) (fst (snd (wcert_model_at b e s))) (snd (snd (wcert_model_at b e s))))"
proof -
  obtain u v z h sn ta where E: "e = (u,v,z)" "s = (h,sn,ta)" by (cases e; cases s) auto
  note H = assms[unfolded E fst_conv]
  show "tval (tscan b (e#es) (fst s) (fst (snd s)) (snd (snd s))) =
    tval (tscan b es (fst (wcert_model_at b e s))
      (fst (snd (wcert_model_at b e s))) (snd (snd (wcert_model_at b e s))))"
    using H unfolding E wcert_model_at_def by (cases "sn[u:=True] ! v") simp_all
  show "ttime (tscan b (e#es) (fst s) (fst (snd s)) (snd (snd s))) =
     (3 * (fst s - fst (wcert_model_at b e s)) + 11)
       + ttime (tscan b es (fst (wcert_model_at b e s)) (fst (snd (wcert_model_at b e s))) (snd (snd (wcert_model_at b e s))))"
    using H unfolding E wcert_model_at_def by (cases "sn[u:=True] ! v") (simp_all add: add_ac)
qed

lemma wcert_at_spec:
  assumes I: "i < length es" "es ! i = (u,v,z)" "i+1 < max_snat LENGTH('l::len2)"
    and W: "h \<le> b" "b < LENGTH('l)"
    and U: "u < length sn" "v < length sn" "u < length ta" "v < length ta"
  defines "r \<equiv> wcert_model_at b (u,v,z) (h,sn,ta)"
  shows "wcert_at TYPE('l) b es (i,h,sn,ta) \<le>
     SPECT (emb (\<lambda>q. q=(Suc i,r)) (lift_acost ((7 * (h-fst r) + 15) *m Kpub_cert)))"
proof -
  let ?K = Kpub_cert
  let ?sn = "sn[u:=True]"
  let ?s = "?sn ! v"
  let ?a = "ta ! u"
  let ?c = "ta ! v"
  let ?d = "7 * (h-fst r)"
  let ?P = "\<lambda>q. q = r"
  let ?hit = "doN { c \<leftarrow> mop_array_nth ta v;
                  h' \<leftarrow> wcert_trim TYPE('l) h z ?a c;
                  RETURN (h',?sn,ta) }"
  let ?miss = "doN { sn'' \<leftarrow> mop_array_upd ?sn v True;
                   t \<leftarrow> wcert_residue TYPE('l) b z ?a;
                   ta' \<leftarrow> mop_array_upd ta v t;
                   RETURN (h,sn'',ta') }"
  have h: "h < LENGTH('l)" using W by simp
  have v: "v < length ?sn" using U by simp
  have T: "MIf ?s ?hit ?miss \<le> SPECT (emb ?P (lift_acost (((1+(?d+8))+1) *m ?K)))"
  proof (rule mif_K[OF _ _ Kpub_cert_prim(1)])
    assume S: "?s"
    have R: "r = (fst (trim_bits h (z+?a-?c)),?sn,ta)" unfolding r_def wcert_model_at_def using S by simp
    have X: "?hit \<le> SPECT (emb ?P (lift_acost ((1+((?d+8)+0)) *m ?K)))"
      apply (rule spec_bindK[OF nth_K[OF U(4) Kpub_cert_parts(1)]], hypsubst)
      unfolding R fst_conv
      apply (rule spec_bindK[OF spec_weaken[OF wcert_trim_spec[OF h] costmult_mono_right[OF Kpub_cert_parts(5)]]], hypsubst)
      by (rule spec_retK, rule refl)
    have e: "1+((?d+8)+0) = 1+(?d+8)" by simp
    show "?hit \<le> SPECT (emb ?P (lift_acost ((1+(?d+8)) *m ?K)))" by (rule X[unfolded e])
  next
    assume S: "\<not>?s"
    have R: "r = (h,?sn[v:=True],ta[v:=take_bit b (z+?a)])" unfolding r_def wcert_model_at_def using S by simp
    have X: "?miss \<le> SPECT (emb ?P (lift_acost ((1+(4+(1+0))) *m ?K)))"
      apply (rule spec_bindK[OF wcert_set_K[OF v]], hypsubst)
      apply (rule spec_bindK[OF spec_weaken[OF wcert_residue_spec[OF W(2)] costmult_mono_right[OF Kpub_cert_parts(5)]]], hypsubst)
      apply (rule spec_bindK[OF wcert_set_K[OF U(4)]], hypsubst)
      unfolding R by (rule spec_retK, rule refl)
    show "?miss \<le> SPECT (emb ?P (lift_acost ((1+(?d+8)) *m ?K)))"
      by (rule spec_moreK[OF X]) simp
  qed
  have X: "wcert_at TYPE('l) b es (i,h,sn,ta) \<le>
    SPECT (emb (\<lambda>q. q=(Suc i,r)) (lift_acost ((1+(1+(1+(1+(((1+(?d+8))+1)+(1+0)))))) *m ?K)))"
    unfolding wcert_at_def prod.case
    apply (rule spec_bindK[OF nth_K[OF I(1) Kpub_cert_parts(1)]], hypsubst)
    apply (simp only: I(2) prod.case)
    apply (rule spec_bindK[OF wcert_set_K[OF U(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF v Kpub_cert_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF U(3) Kpub_cert_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF T], hypsubst)
    apply (rule spec_assertK[OF I(3)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_cert_prim(4)]], hypsubst)
    by (rule spec_retK) simp
  have e: "1+(1+(1+(1+(((1+(?d+8))+1)+(1+0))))) = ?d+15" by presburger
  show ?thesis by (rule X[unfolded e])
qed

lemma wcert_go_spec:
  "wcert_go m q \<le> SPECT
      [(fst q < m \<and> 0 < fst (snd q)) \<mapsto> lift_acost (3 *m Kpub_cert)]"
proof -
  obtain i h sn ta where Q: "q = (i,h,sn,ta)" by (cases q) auto
  have R: "wcert_go m q \<le> SPECT
    (emb (\<lambda>r. r = (i < m \<and> 0 < h)) (lift_acost ((1+(1+1)) *m Kpub_cert)))"
    unfolding Q wcert_go_def prod.case
    apply (rule spec_bindK[OF specc2_K[OF Kpub_cert_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpub_cert_parts(4)]], hypsubst)
    by (rule specc2_K[OF Kpub_cert_prim(6)])
  have E: "1+(1+1) = (3::nat)" by simp
  show ?thesis unfolding Q fst_conv snd_conv SPECT_single_emb' by (rule R[unfolded E Q])
qed

lemma tscan_time_pos: "0 < ttime (tscan b es h sn ta)"
proof (cases es)
  case Nil then show ?thesis by simp
next
  case (Cons e xs)
  obtain u v z where E: "e=(u,v,z)" by (cases e)
  show ?thesis unfolding Cons E by simp
qed

lemma tscan_stop: "tval (tscan b es 0 sn ta) = (0,sn,ta)"
proof (cases es)
  case Nil then show ?thesis by simp
next
  case (Cons e xs)
  obtain u v z where E: "e=(u,v,z)" by (cases e)
  show ?thesis unfolding Cons E by simp
qed

definition wcert_remaining :: "nat \<Rightarrow> arc list \<Rightarrow> wcert_loop_st \<Rightarrow> wcert_st tick" where
  "wcert_remaining b es q = (case q of (i,h,sn,ta) \<Rightarrow> tscan b (drop i es) h sn ta)"

lemma wcert_remaining_pos: "0 < ttime (wcert_remaining b es q)"
  unfolding wcert_remaining_def by (cases q) (auto intro: tscan_time_pos)

lemma wcert_remaining_call:
  fixes b :: nat
  assumes "fst q < length es" "0 < fst (snd q)"
  defines "q' \<equiv> (Suc (fst q),wcert_model_at b (es ! fst q) (snd q))"
  shows "tval (wcert_remaining b es q) = tval (wcert_remaining b es q')"
    "ttime (wcert_remaining b es q) =
      (3 * (fst (snd q)-fst (snd q'))+11) + ttime (wcert_remaining b es q')"
proof -
  obtain i h sn ta where Q: "q = (i,h,sn,ta)" by (cases q) auto
  have i: "i < length es" and h: "0 < fst (h,sn,ta)" using assms unfolding Q by simp_all
  have D: "drop i es = es ! i # drop (Suc i) es" by (rule Cons_nth_drop_Suc[OF i, symmetric])
  show "tval (wcert_remaining b es q) = tval (wcert_remaining b es q')"
    unfolding q'_def Q fst_conv snd_conv wcert_remaining_def prod.case D
    using wcert_counted_at(1)[OF h, of b "es ! i" "drop (Suc i) es"] by (cases "wcert_model_at b (es ! i) (h,sn,ta)") auto
  show "ttime (wcert_remaining b es q) =
    (3 * (fst (snd q)-fst (snd q'))+11) + ttime (wcert_remaining b es q')"
    unfolding q'_def Q fst_conv snd_conv wcert_remaining_def prod.case D
    using wcert_counted_at(2)[OF h, of b "es ! i" "drop (Suc i) es"] by (cases "wcert_model_at b (es ! i) (h,sn,ta)") auto
qed

lemma wcert_remaining_exit:
  assumes "m = length es" "\<not> (fst q<m \<and> 0 < fst (snd q))"
  shows "tval (wcert_remaining b es q) = snd q"
proof -
  obtain i h sn ta where Q: "q = (i,h,sn,ta)" by (cases q) auto
  show ?thesis unfolding Q wcert_remaining_def prod.case snd_conv
    using assms unfolding Q by (cases "i<m") (auto simp: tscan_stop)
qed

lemma wcert_time_split:
  fixes t u d :: nat
  assumes "t=(3*d+11)+u" "0<u"
  shows "3*(t-1) = 3*(u-1) + 3*(3*d+11)"
  using assms by presburger

theorem wcert_scan_simr:
  assumes m: "m = length es" "m < max_snat LENGTH('l::len2)"
    and W: "h \<le> b" "b < LENGTH('l)"
    and L: "length sn=n" "length ta=n"
    and A: "\<forall>(u,v,z)\<in>set es. u<n \<and> v<n"
  shows "simr (=) (5 *m Kpub_cert) (tscan b es h sn ta)
     (wcert_scan TYPE('l) b m es (h,sn,ta))"
proof -
  let ?K = Kpub_cert
  let ?body = "wcert_at TYPE('l) b es"
  let ?s0 = "(0,h,sn,ta)"
  let ?R = "wcert_remaining b es"
  let ?T = "\<lambda>q. ttime (?R q)"
  let ?V = "tval (?R ?s0)"
  let ?G = "\<lambda>q. fst q < m \<and> 0 < fst (snd q)"
  let ?I = "\<lambda>q. fst q \<le> m \<and> fst (snd q) \<le> b \<and>
     length (fst (snd (snd q)))=n \<and> length (snd (snd (snd q)))=n \<and> tval (?R q)=?V"
  let ?Q = "\<lambda>q. wcert_model_at b (es ! fst q) (snd q)"
  let ?d = "\<lambda>q. fst (snd q) - fst (?Q q)"
  let ?B = "\<lambda>q. (7 * ?d q + 15) *m ?K"
  let ?E = "\<lambda>q. (3*(?T q-1)) *m ?K"
  let ?C = "3 *m ?K"
  let ?J = "cost ''if'' 1"
  let ?CC = "cost ''call'' 1"
  let ?M = "monadic_WHILEIT (\<lambda>_. True) (wcert_go m) ?body ?s0"
  have Z: "?M \<le> SPECT (emb (\<lambda>q. ?I q \<and> \<not>?G q) (lift_acost (?E ?s0 + (?C + ?J + ?CC))))"
  proof (rule while_rule[where I="?I" and g="?G" and E="?E" and B="?B" and Cc="?C"])
    show "?I ?s0" using L W by simp
    show "wfR2 (?E q)" for q by (rule wfR2_costmult[OF wfR2_Kpub_cert])
    fix q assume I: "?I q"
    show "wcert_go m q \<le> SPECT [?G q \<mapsto> lift_acost ?C]" by (rule wcert_go_spec)
  next
    fix q assume I: "?I q" and G: "?G q"
    obtain i' h' sn' ta' where q: "q = (i',h',sn',ta')" by (cases q) auto
    let ?q = "(Suc (fst q),?Q q)"
    have i: "i'<length es" and hp: "0 < fst (snd q)" using G m(1) unfolding q by simp_all
    have wi: "i'+1 < max_snat LENGTH('l)" using i m by presburger
    obtain u v z where E: "es ! i' = (u,v,z)" by (cases "es ! i'") auto
    have uv: "u<n" "v<n" using A nth_mem[OF i] unfolding E by auto
    have L': "length sn'=n" "length ta'=n" "h'\<le>b" using I unfolding q by simp_all
    have S: "tval (?R q) = tval (?R ?q)"
      by (rule wcert_remaining_call(1)[OF _ hp]) (use i q in simp)
    have I': "?I ?q" using I G S wcert_model_bounds[of b "es ! fst q" "snd q"] by auto
    have T: "?T q = (3 * ?d q+11) + ?T ?q"
      by (rule wcert_remaining_call(2)[OF _ hp, simplified]) (use i q in simp)
    have e: "3*(?T q-1) = 3*(?T ?q-1) + 3*(3 * ?d q+11)"
      by (rule wcert_time_split[OF T wcert_remaining_pos])
    have EC: "?E q = ?E ?q + (3*(3 * ?d q+11)) *m ?K"
      unfolding e costmult_add_left ..
    have U: "?C + ?B q + ?J + ?CC \<le>
           ?C + ?B q + (1 *m ?K) + (1 *m ?K)"
      unfolding costmult_one
      by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF acost_le_refl Kpub_cert_prim(1)] Kpub_cert_prim(2)])
    have U': "?C + ?B q + ?J + ?CC \<le> (3*(3 * ?d q+11)) *m ?K"
    proof -
      note U
      also have "?C + ?B q + (1 *m ?K) + (1 *m ?K) = (3+(7 * ?d q+15)+1+1) *m ?K"
        by (simp only: costmult_add_left)
      also have "\<dots> \<le> (3*(3 * ?d q+11)) *m ?K"
      proof (rule costmult_mono_left)
        have "3+(7*d+15)+1+1 \<le> (3*(3*d+11)::nat)" for d by presburger
        then show "3+(7 * ?d q+15)+1+1 \<le> 3*(3 * ?d q+11)" .
      qed
      finally show ?thesis .
    qed
    have E': "?E ?q + (?C + ?B q + ?J + ?CC) \<le> ?E q"
      unfolding EC by (rule acost_add_mono_nat[OF acost_le_refl U'])
    have S': "?body q \<le> SPECT (emb (\<lambda>r. r=?q) (lift_acost (?B q)))"
      unfolding q fst_conv snd_conv E
      by (rule wcert_at_spec[OF i E wi L'(3) W(2)]) (use L' uv in simp_all)
    show "?body q \<le> SPECT (emb (\<lambda>r. ?I r \<and> ?E r + (?C + ?B q + ?J + ?CC) \<le> ?E q) (lift_acost (?B q)))"
      by (rule spec_postK[OF S']) (use I' E' in auto)
  qed
  have B: "?C + ?J + ?CC \<le> ?C + (1 *m ?K) + (1 *m ?K)"
    unfolding costmult_one
    by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF acost_le_refl Kpub_cert_prim(1)] Kpub_cert_prim(2)])
  have e: "3+1+1 = (5::nat)" by simp
  have B': "?C + ?J + ?CC \<le> 5 *m ?K"
  proof -
    note B
    also have "?C + (1 *m ?K) + (1 *m ?K) = (3+1+1) *m ?K"
      by (simp only: costmult_add_left)
    also have "\<dots> = 5 *m ?K" unfolding e ..
    finally show ?thesis .
  qed
  have Lim: "?E ?s0 + (?C + ?J + ?CC) \<le> (5 * ?T ?s0) *m ?K"
  proof -
    have "?E ?s0 + (?C + ?J + ?CC) \<le> ?E ?s0 + (5 *m ?K)"
      by (rule acost_add_mono_nat[OF acost_le_refl B'])
    also have "\<dots> \<le> (5 * ?T ?s0) *m ?K"
      unfolding costmult_add_left[symmetric]
    proof (rule costmult_mono_left)
      have "0<t \<Longrightarrow> 3*(t-1)+5 \<le> (5*t::nat)" for t by presburger
      then show "3*(?T ?s0-1)+5 \<le> 5 * ?T ?s0" using wcert_remaining_pos by blast
    qed
    finally show ?thesis .
  qed
  have M: "?M \<le> SPECT (emb (\<lambda>q. snd q=?V) (lift_acost ((5 * ?T ?s0) *m ?K)))"
    apply (rule spec_weaken[OF _ Lim])
    apply (rule spec_postK[OF Z])
    using wcert_remaining_exit[OF m(1)] by metis
  have S: "wcert_scan TYPE('l) b m es (h,sn,ta) \<le> SPECT
    (emb (\<lambda>r. r=?V) (lift_acost (((5 * ?T ?s0)+0) *m ?K)))"
    unfolding wcert_scan_def
    apply (rule spec_bindK[OF M])
    apply (simp only: case_prod_beta)
    by (rule spec_retK, rule refl)
  show ?thesis unfolding simr_def costmult_assoc
    using S unfolding wcert_remaining_def prod.case drop_0 add_0
    by (simp only: add_0_right mult.commute)
qed

theorem wpub_cert_simr:
  assumes m: "m = length es" "m < max_snat LENGTH('l::len2)"
    and h: "h < LENGTH('l)" and n: "0<n"
    and A: "\<forall>(u,v,z)\<in>set es. u<n \<and> v<n"
  shows "simr (=) (5 *m Kpub_cert) (tcert n h es) (wpub_cert TYPE('l) n h m es)"
proof -
  let ?K = Kpub_cert
  let ?base_mark = "replicate n False"
  let ?sn = "?base_mark[0:=True]"
  let ?ta = "replicate n (0::int)"
  let ?r = "tscan h es h ?sn ?ta"
  let ?Q = "\<lambda>q. q=tval ?r"
  have A0: "length ?sn=n" "length ?ta=n" by simp_all
  have S: "wcert_scan TYPE('l) h m es (h,?sn,?ta) \<le> SPECT
     (emb ?Q (lift_acost ((ttime ?r * 5) *m ?K)))"
    by (rule wcert_scan_simr[OF m le_refl h A0 A, unfolded simr_def costmult_assoc])
  have B: "mop_array_new bool1_assn False n \<le> SPECT
       (emb (\<lambda>q. q=?base_mark) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_cert_parts(3)]])
  have L: "wmsetup_labels TYPE('l) n \<le> SPECT
       (emb (\<lambda>q. q=?ta) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kpub_cert_parts(3)]])
  have U: "0 < length ?base_mark" using n by simp
  have X: "wpub_cert TYPE('l) n h m es \<le> SPECT
        (emb ?Q (lift_acost (((n+1)+(1+((n+1)+(ttime ?r * 5)))) *m ?K)))"
    unfolding wpub_cert_def
    apply (rule spec_bindK[OF B], hypsubst)
    apply (rule spec_bindK[OF wcert_set_K[OF U]], hypsubst)
    apply (rule spec_bindK[OF L], hypsubst)
    by (rule S)
  have V: "tval (tcert n h es) = tval ?r" unfolding tcert_flat by simp
  have T: "ttime (tcert n h es) = 2*n+3+ttime ?r" unfolding tcert_flat by (simp add: add_ac)
  show ?thesis unfolding simr_def V T costmult_assoc
  proof (rule spec_moreK[OF X])
    have "(n+1)+(1+((n+1)+(t*5))) \<le> (2*n+3+t)*5" for t :: nat by presburger
    then show "(n+1)+(1+((n+1)+(ttime ?r * 5))) \<le> (2*n+3+ttime ?r)*5" .
  qed
qed

lemma wcert_scan_layout:
  "fst (tval (tscan b es h sn ta)) \<le> h \<and>
   length (fst (snd (tval (tscan b es h sn ta)))) = length sn \<and>
   length (snd (snd (tval (tscan b es h sn ta)))) = length ta"
proof (induction es arbitrary: h sn ta)
  case Nil then show ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases "0<h")
    case False then have "h=0" by simp
    then show ?thesis by (simp only: tscan_stop fst_conv snd_conv le_refl)
  next
    case True
    let ?r = "wcert_model_at b e (h,sn,ta)"
    have hp: "0<fst (h,sn,ta)" using True by simp
    note T = wcert_counted_at(1)[OF hp, of b e es, unfolded fst_conv snd_conv]
    note I = Cons.IH[of "fst ?r" "fst (snd ?r)" "snd (snd ?r)"]
    note W = wcert_model_bounds[of b e "(h,sn,ta)", unfolded fst_conv snd_conv]
    show ?thesis unfolding T using I W by auto
  qed
qed

lemma wpub_cert_layout:
  "fst (tval (tcert n h es)) \<le> h"
  "length (fst (snd (tval (tcert n h es)))) = n"
  "length (snd (snd (tval (tcert n h es)))) = n"
  using wcert_scan_layout[of h es h "(replicate n False)[0:=True]" "replicate n 0"]
  unfolding tcert_flat by simp_all

lemmas wcert_scan_llvm =
  llvm_costed_refinement[OF wcert_scan_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wcert_scan_simr[unfolded simr_def]]

lemmas wpub_cert_llvm =
  llvm_costed_refinement[OF wpub_cert_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_cert_simr[unfolded simr_def]]

lemma wfR2_wpub_cert: "wfR2 (5 *m Kpub_cert)"
  by (rule wfR2_costmult[OF wfR2_Kpub_cert])

lemmas [public_word_checks] =
  wcert_scan_simr wcert_scan_llvm wpub_cert_simr wpub_cert_llvm wfR2_wpub_cert wpub_cert_layout

end
