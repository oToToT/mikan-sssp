section \<open>Replaying the saved centers in LLVM\<close>
theory Deep_Pass_W
  imports Deep_Saved_W "Mikan_Deep_RAM.Deep_Pass_Bill"
begin

type_synonym wsaved_array = "bool \<times> (nat \<times> nat) list"
type_synonym wwide_record = "(nat \<times> nat) list \<times> wrs"
type_synonym wwide_table = "wsaved_array option list"
type_synonym wwide_output = "(bool \<times> wwide_record) option list"
type_synonym wwide_acc = "wide_state \<times> wwide_table \<times> wwide_output"

abbreviation "wwide_record_assn TY \<equiv> bkt_assn TY \<times>\<^sub>a wrs_assn TY"
abbreviation "wwide_table_assn TY \<equiv> eoarray_assn (bool1_assn \<times>\<^sub>a bkt_assn TY)"
abbreviation "wwide_output_assn TY \<equiv> eoarray_assn (bool1_assn \<times>\<^sub>a wwide_record_assn TY)"
abbreviation "wwide_state_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a snat_assn' TY"
abbreviation "wwide_acc_assn TY \<equiv> wwide_state_assn TY \<times>\<^sub>a wwide_table_assn TY \<times>\<^sub>a wwide_output_assn TY"

definition wwide_step :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow>
    wide_state \<Rightarrow> (wide_state \<times> wwide_record,ecost) nrest" where
  "wwide_step TY N mass btab L T g n D den peel fuel pts av = (case av of (a,v) \<Rightarrow> doN {
     (kept,light,heavy,i,j,lo,hi) \<leftarrow> wwide_visit TY mass pts btab L T g n D den peel a fuel;
     k \<leftarrow> MIf light (RETURN i) (RETURN 0);
     bv \<leftarrow> wunmark TY N mass kept k a v;
     RETURN (bv,kept,light,heavy,i,j,lo,hi) })"

text \<open>The table grows from right to left when an attempt restarts.
  Processing the occupied suffix in increasing index order visits the
  newest center first. Each step restores its input cell and fills a
  previously empty output cell. Retain the direction in that cell
  so that the merge can order the two children even after the saved
  arrays have been freed.\<close>

definition wwide_body :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    wwide_acc \<Rightarrow> (wwide_acc,ecost) nrest" where
  "wwide_body TY N mass btab L T g n D den peel fuel base i acc =
    (case acc of (av,cs,rs) \<Rightarrow> doN {
       ASSERT (base + i < max_snat LENGTH('l));
       j \<leftarrow> SPECc2 ''add'' (+) base i;
       ((out,pts),cs) \<leftarrow> mop_oarray_extract cs j;
       (bv,z) \<leftarrow> wwide_step TY N mass btab L T g n D den peel fuel pts av;
       cs \<leftarrow> mop_oarray_upd cs j (out,pts);
       rs \<leftarrow> mop_oarray_upd rs i (out,z);
       RETURN (bv,cs,rs) })"

definition wwide_pass :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    wide_state \<Rightarrow> wwide_table \<Rightarrow> (wwide_acc,ecost) nrest" where
  "wwide_pass TY N mass btab L T g n D den peel fuel base num av cs = doN {
     rs \<leftarrow> mop_oarray_new num;
     wfor TY 0 num (wwide_body TY N mass btab L T g n D den peel fuel base) (av,cs,rs) }"

sepref_register "wwide_step TYPE('l::len2)" "wwide_body TYPE('l::len2)" "wwide_pass TYPE('l::len2)"

sepref_def wwide_step_impl is "uncurry12 (PR_CONST (wwide_step TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wwide_state_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wwide_state_assn TYPE('l) \<times>\<^sub>a wwide_record_assn TYPE('l)"
  unfolding PR_CONST_def wwide_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wwide_body_impl is "uncurry13 (PR_CONST (wwide_body TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wwide_acc_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wwide_acc_assn TYPE('l)"
  unfolding PR_CONST_def wwide_body_def
  by sepref_solver

sepref_def wwide_pass_impl is "uncurry14 (PR_CONST (wwide_pass TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wwide_state_assn TYPE('l))\<^sup>d
      *\<^sub>a (wwide_table_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wwide_acc_assn TYPE('l)"
  unfolding PR_CONST_def wwide_pass_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kwide_pass :: "(char list,nat) acost" where
  "Kwide_pass = Kwide_visit + Ku + cost ''if'' 1 + cost ''add'' 1 +
     mop_array_nth_cost + mop_array_upd_cost + cost'_narray_new 1 + for_it_cost + for_exit_cost"

lemma wfR2_Kwide_pass: "wfR2 Kwide_pass"
  unfolding Kwide_pass_def Ku_def using wfR2_Kwide_visit wfR2_blk_um
  by (simp add: for_it_cost_def for_exit_cost_def)

lemma pass_costs:
  "Kwide_visit \<le> Kwide_pass" "Ku \<le> Kwide_pass" "cost ''if'' 1 \<le> Kwide_pass"
  "cost ''add'' 1 \<le> Kwide_pass" "mop_array_nth_cost \<le> Kwide_pass" "mop_array_upd_cost \<le> Kwide_pass"
  "cost'_narray_new 1 \<le> Kwide_pass" "for_it_cost \<le> Kwide_pass" "for_exit_cost \<le> Kwide_pass"
  unfolding Kwide_pass_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition wrecord_abs :: "wwide_record \<Rightarrow> wide_record" where
  "wrecord_abs x = (map hrec (fst x),zab (snd x))"

abbreviation "wdirected_abs r \<equiv> wrecord_abs (snd r)"

definition wsaved_abs :: "wsaved_array \<Rightarrow> saved_array" where
  "wsaved_abs p = (fst p,map hrec (snd p))"

lemma wremove_count:
  "simr (=) Kwide_pass (step 1 (remove_count (zab (light,heavy,i,j,lo,hi))))
     (MIf light (RETURNT i) (RETURNT 0))"
  unfolding simr_def tick_simps
  by (rule spec_moreK[OF mif_K[OF _ _ pass_costs(3), where n=0]])
     (auto intro!: ret_spec simp: zab_def split: if_splits)

context candidate_attempt
begin

abbreviation "machine_step TY \<equiv> wwide_step TY N mass btab L (G.vol P) B.bG wide_count D
   wide_den wide_peel (2^(2^e))"

abbreviation "machine_body TY \<equiv> wwide_body TY N mass btab L (G.vol P) B.bG wide_count D
   wide_den wide_peel (2^(2^e))"

abbreviation "machine_pass TY \<equiv> wwide_pass TY N mass btab L (G.vol P) B.bG wide_count D
   wide_den wide_peel (2^(2^e))"

lemma wwide_step_simr:
  assumes ok: "saved_ok z (out,map hrec pts)" and ml: "length mass = N" and al: "length (fst av) = N"
    and C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and bt: "Tm < length btab"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>x y. y = (fst x,wrecord_abs (snd x))) Kwide_pass
    (saved_step (map hrec pts) av) (machine_step TYPE('l) pts av)"
proof -
  obtain a v where av: "av = (a,v)" by (cases av)
  have a: "length a = N" using al by (simp only: av fst_conv)
  obtain s ps where recs: "records_ok out P s ps" and p: "rebased (6*D) ps = map hrec pts"
    using ok by (auto simp: saved_ok_def split: prod.splits)
  interpret R: rreader mass "map hrec pts" btab L "G.vol P" B.bG wide_count D wide_den wide_peel
    by (rule saved_reader)
  note bounds = saved_bounds[OF recs C large, unfolded p]
  have sub: "set (map snd ps) \<subseteq> P" using recs unfolding records_ok_def by blast
  have names: "map snd ps = map snd pts"
    using arg_cong[OF p, of "map snd"] by (simp only: rebased_snd cutab_hrec)
  have valid: "\<forall>x\<in>set pts. snd x < length mass" "\<forall>x\<in>set pts. snd x < length a"
    using sub[unfolded names] P(1) region by (auto simp: ml a)
  have tab: "G.vol P < length btab" by (rule le_less_trans[OF bounds(3) bt])
  have fuel: "0 < (2::nat)^(2^e)" by simp
  have fL: "24*L < max_snat LENGTH('l)"
    by (rule le_less_trans[OF wide_levels_bound[OF C]]) (use cube_fit(1)[OF fit] in linarith)
  have len: "length pts \<le> B" using bounds(1) unfolding R.rconst_def by simp
  note visit = simr_mono[OF R.wwide_visit_simr[OF refl valid bounds(1) tab fit bounds(2) fL fuel]
    pass_costs(1)]
  let ?run = "R.rwide_visit a (2^(2^e))"
  show ?thesis unfolding rwide_step_def wwide_step_def av prod.case fst_conv snd_conv
    apply (rule simr_bind[OF visit])
    subgoal for x
    proof -
      obtain kept light heavy i j lo hi where eq: "x = (kept,light,heavy,i,j,lo,hi)" by (cases x)
      let ?z = "(light,heavy,i,j,lo,hi)"
      let ?k = "remove_count (zab ?z)"
      assume r: "tval ?run = (map hrec (fst x), zab (snd x))"
      have l: "length kept \<le> length pts"
        using arg_cong[OF r, of "\<lambda>y. length (fst y)"] live_records_bounds(1)[of a "map hrec pts"]
        by (simp only: R.rwide_visit_value eq fst_conv length_map)
      have f: "min ?k (length kept) < max_snat LENGTH('l)"
        using l len cube_fit(1)[OF fit] by linarith
      have um: "simr (=) Kwide_pass (unmark a v ?k (map hrec kept))
             (wunmark TYPE('l) N mass kept ?k a v)"
        unfolding simr_def by (rule spec_weaken[OF wunmark_spec[OF refl ml a f] costmult_mono_right[OF pass_costs(2)]])
      show ?thesis unfolding r eq prod.case fst_conv snd_conv
        apply (rule simr_bind[OF wremove_count])
        apply (simp only: tick_simps, hypsubst)
        apply (rule simr_bind[OF um])
        by (rule simr_ret) (simp add: wrecord_abs_def)
    qed
    done
qed

lemma wwide_body_spec:
  assumes ok: "saved_ok z (wsaved_abs p)" and ml: "length mass = N" and al: "length (fst av) = N"
    and C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and bt: "Tm < length btab"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and input: "base + i < length cs" "cs ! (base+i) = Some p" "base + i < max_snat LENGTH('l)"
    and dst: "i < length rs" "rs ! i = None"
  defines "x \<equiv> saved_step (snd (wsaved_abs p)) av"
  shows "machine_body TYPE('l) base i (av,cs,rs) \<le>
    SPECT (emb (\<lambda>y. \<exists>r. y = (fst (tval x),cs,rs[i := Some (fst p,r)]) \<and> wrecord_abs r = snd (tval x))
      (lift_acost ((ttime x + 4) *m Kwide_pass)))"
proof -
  let ?j = "base+i"
  let ?c = "cs[?j := None]"
  have full: "cs ! ?j \<noteq> None" using input by simp
  note get = extract_K[OF input(1) full pass_costs(5), unfolded input(2) option.sel]
  have empty: "?j < length ?c" "?c ! ?j = None" using input by simp_all
  have restore: "?c[?j := Some p] = cs"
    by (simp only: list_update_overwrite input(2)[symmetric] list_update_id)
  note put = upd_K[OF empty pass_costs(6), of p, unfolded restore]
  obtain out pts where p: "p = (out,pts)" by (cases p)
  note step = wwide_step_simr[OF ok[unfolded p wsaved_abs_def fst_conv snd_conv] ml al C large bt fit,
    unfolded simr_def]
  have exact: "1 + (1 + (j + (1 + (1 + 0)))) = j + 4" for j :: nat by arith
  show ?thesis unfolding wwide_body_def prod.case exact[symmetric, of "ttime x"]
    apply (rule spec_assertK[OF input(3)])
    apply (rule spec_bindK[OF specc2_K[OF pass_costs(4)]], hypsubst)
    apply (rule spec_bindK[OF get[unfolded p]], hypsubst)
    apply (simp only: prod.case x_def p wsaved_abs_def fst_conv snd_conv)
    apply (rule spec_bindK[OF step])
    apply (simp only: case_prod_beta)
    apply (rule spec_bindK[OF put[unfolded p]], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF dst pass_costs(6)]], hypsubst)
    by (rule spec_retK) (simp only: fst_conv snd_conv; rule exI; rule conjI; rule refl)
qed

abbreviation "pass_prefix xs av i \<equiv> saved_pass (take i (map wsaved_abs xs)) av"
abbreviation "pass_at xs av i \<equiv>
  saved_step (snd (wsaved_abs (xs ! i))) (fst (tval (pass_prefix xs av i)))"

lemma pass_prefix_suc:
  assumes i: "i < length xs"
  shows "tval (pass_prefix xs av (Suc i)) =
    (fst (tval (pass_at xs av i)),snd (tval (pass_prefix xs av i)) @ [snd (tval (pass_at xs av i))])"
    "ttime (pass_prefix xs av (Suc i)) = ttime (pass_prefix xs av i) + (ttime (pass_at xs av i) + 4)"
proof -
  have j: "i < length (map wsaved_abs xs)" using i by simp
  show "tval (pass_prefix xs av (Suc i)) =
    (fst (tval (pass_at xs av i)),snd (tval (pass_prefix xs av i)) @ [snd (tval (pass_at xs av i))])"
    "ttime (pass_prefix xs av (Suc i)) = ttime (pass_prefix xs av i) + (ttime (pass_at xs av i) + 4)"
    by (simp_all only: take_Suc_conv_app_nth[OF j] nth_map[OF i] rwide_pass_snoc Let_def)
qed

lemma pass_prefix_time:
  assumes "j \<le> length xs"
  shows "sum_list (map (\<lambda>i. ttime (pass_at xs av i) + 4 + 1) [0..<j]) + 1 =
     ttime (pass_prefix xs av j) + j"
  using assms
proof (induction j)
  case 0 then show ?case by simp
next
  case (Suc j)
  have i: "j < length xs" using Suc.prems by simp
  show ?case using Suc.IH[OF less_imp_le[OF i]] by (simp only: upt_Suc_append[OF zero_le]
    map_append sum_list_append pass_prefix_suc(2)[OF i] list.map sum_list.Cons sum_list.Nil; arith)
qed

definition pass_inv where
  "pass_inv base xs av i s \<longleftrightarrow>
    (\<exists>rs. s = (fst (tval (pass_prefix xs av i)),replicate base None @ map Some xs,
       map Some rs @ replicate (length xs - i) None) \<and>
       map fst rs = take i (map fst xs) \<and>
       map wdirected_abs rs = snd (tval (pass_prefix xs av i)))"

lemma wwide_body_inv:
  assumes good: "list_all2 saved_ok cs (map wsaved_abs xs)" and init: "wide_state_ok P av"
    and ml: "length mass = N" and C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and bt: "Tm < length btab"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and size: "base + length xs < max_snat LENGTH('l)"
    and i: "i < length xs" and inv: "pass_inv base xs av i s"
  shows "machine_body TYPE('l) base i s \<le> SPECT (emb (pass_inv base xs av (Suc i))
      (lift_acost ((ttime (pass_at xs av i) + 4) *m Kwide_pass)))"
proof -
  let ?p = "pass_prefix xs av i"
  let ?v = "fst (tval ?p)"
  let ?cs = "replicate base None @ map Some xs"
  obtain rs where s: "s = (?v,?cs,map Some rs @ replicate (length xs - i) None)"
    and dirs: "map fst rs = take i (map fst xs)"
    and out: "map wdirected_abs rs = snd (tval ?p)" using inv by (auto simp: pass_inv_def)
  let ?rs = "map Some rs @ replicate (length xs - i) None"
  have m: "length rs = i" using arg_cong[OF out, of length] i by (simp add: rwide_pass_length)
  have j: "i < length (map wsaved_abs xs)" using i by simp
  note p = list_all2_nthD2[OF good j, unfolded nth_map[OF i]]
  have v: "length (fst ?v) = N"
    using saved_pass_spec[OF list_all2_takeI[where n=i, OF good] subset_refl init]
    unfolding wide_state_ok_def by blast
  have src: "base+i < length ?cs" "?cs ! (base+i) = Some (xs ! i)" "base+i < max_snat LENGTH('l)"
    using i size by (simp_all add: nth_append)
  have dst: "i < length ?rs" "?rs ! i = None" using m i by (simp_all add: nth_append)
  have upd: "?rs[i := Some r] = map Some (rs @ [r]) @ replicate (length xs - Suc i) None" for r
  proof -
    have d: "length xs - i = Suc (length xs - Suc i)" using i by simp
    show ?thesis unfolding d replicate_Suc
      using list_update_length[of "map Some rs" None "replicate (length xs - Suc i) None" "Some r"]
      by (simp add: m)
  qed
  have bits: "take (Suc i) (map fst xs) = map fst rs @ [fst (xs ! i)]"
    unfolding dirs by (subst take_Suc_conv_app_nth) (simp_all add: i)
  show ?thesis unfolding s
    apply (rule spec_postK[OF wwide_body_spec[OF p ml v C large bt fit src dst]])
    apply (elim exE conjE)
    subgoal for y r
      unfolding pass_inv_def pass_prefix_suc(1)[OF i] fst_conv snd_conv
      by (rule exI[of _ "rs @ [(fst (xs ! i),r)]"]) (simp only: map_append list.map out upd bits fst_conv snd_conv)
    done
qed

lemma wwide_pass_cost:
  assumes good: "list_all2 saved_ok cs (map wsaved_abs xs)" and init: "wide_state_ok P av"
    and ml: "length mass = N" and C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and bt: "Tm < length btab"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and size: "base + length xs < max_snat LENGTH('l)"
  shows "machine_pass TYPE('l) base (length xs) av (replicate base None @ map Some xs)
    \<le> SPECT (emb (pass_inv base xs av (length xs))
        (lift_acost ((ttime (saved_pass (map wsaved_abs xs) av) + 2 * length xs + 1) *m Kwide_pass)))"
proof -
  let ?n = "length xs"
  let ?cs = "replicate base None @ map Some xs"
  let ?cost = "\<lambda>i. ttime (pass_at xs av i) + 4"
  let ?I = "pass_inv base xs av"
  have n: "?n < max_snat LENGTH('l)" using size by arith
  have loop: "wfor TYPE('l) 0 ?n (machine_body TYPE('l) base) (av,?cs,replicate ?n None)
      \<le> SPECT (emb (?I ?n) (lift_acost ((sum_list (map (\<lambda>i. ?cost i + 1) [0..<?n]) + 1) *m Kwide_pass)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>i. ?cost i *m Kwide_pass"])
    show "?I 0 (av,?cs,replicate ?n None)" unfolding pass_inv_def by (rule exI[of _ "[]"]) simp
    show "wfR2 (?cost i *m Kwide_pass)" for i by (rule wfR2_costmult[OF wfR2_Kwide_pass])
    show "for_exit_cost \<le> Kwide_pass" by (rule pass_costs(9))
    show "?cost i *m Kwide_pass + for_it_cost \<le> (?cost i + 1) *m Kwide_pass" for i
      by (subst costmult_add_left, rule acost_add_mono_nat[OF acost_le_refl])
         (simp only: costmult_one pass_costs(8))
  next
    fix i s assume "0 \<le> i" and i: "i < ?n" and inv: "?I i s"
    show "machine_body TYPE('l) base i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (?cost i *m Kwide_pass)))"
      by (rule wwide_body_inv[OF good init ml C large bt fit size i inv])
  qed
  have alloc: "mop_oarray_new ?n \<le> SPECT
     (emb (\<lambda>rs. rs = replicate ?n None) (lift_acost ((?n+1) *m Kwide_pass)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF pass_costs(7)]])
  have full: "take ?n (map wsaved_abs xs) = map wsaved_abs xs" by simp
  show ?thesis unfolding wwide_pass_def
    apply (rule spec_moreK[where a="(?n+1) + (ttime (saved_pass (map wsaved_abs xs) av) + ?n)"])
    apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule loop[unfolded pass_prefix_time[OF order_refl] full])
    by arith
qed

text \<open>The extra two units per saved center pay for one output
  slot and one loop iteration. The single term in the size of P pays
  for unmarking across the whole pass.\<close>

definition pass_answer where
  "pass_answer cs xs base av s \<longleftrightarrow>
     wide_state_ok (attempt_region cs) (fst s) \<and>
     fst (snd s) = replicate base None @ map Some xs \<and>
     (\<exists>rs. snd (snd s) = map Some rs \<and>
       map fst rs = map fst xs \<and>
       (fst s,map wdirected_abs rs) = tval (saved_pass (map wsaved_abs xs) av) \<and>
       map (\<lambda>r. rabs (fst (wdirected_abs r)) (snd (wdirected_abs r))) rs =
          wide_trace select_saved wide_peel cs P)"

theorem wwide_pass_bound:
  assumes good: "list_all2 saved_ok cs (map wsaved_abs xs)" and init: "length a = N" "marked a = P"
    and ml: "length mass = N" and C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and bt: "Tm < length btab"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and size: "base + length xs < max_snat LENGTH('l)"
  shows "machine_pass TYPE('l) base (length xs) (a,G.vol P) (replicate base None @ map Some xs)
    \<le> SPECT (emb (pass_answer cs xs base (a,G.vol P))
        (lift_acost (pass_units cs *m Kwide_pass)))"
proof -
  let ?av = "(a,G.vol P)"
  let ?q = "saved_pass (map wsaved_abs xs) ?av"
  have av: "wide_state_ok P ?av" using init by (simp add: wide_state_ok_def)
  have len: "length cs = length xs" using list_all2_lengthD[OF good] by simp
  note r = saved_pass_result[OF good init]
  have t: "ttime ?q + 2 * length xs + 1 \<le> (125 * G.vol P + 161) * length cs + 2 + 10 * card P"
    using r(3) by (simp only: len add_mult_distrib; arith)
  note W = spec_moreK[OF wwide_pass_cost[OF good av ml C large bt fit size] t]
  show ?thesis
  proof (rule spec_postK[OF W])
    fix s assume "pass_inv base xs ?av (length xs) s"
    then obtain rs where s: "s = (fst (tval ?q),replicate base None @ map Some xs,map Some rs)"
      and bits: "map fst rs = map fst xs"
      and out: "map wdirected_abs rs = snd (tval ?q)" by (auto simp: pass_inv_def)
    show "pass_answer cs xs base ?av s"
      unfolding pass_answer_def s fst_conv snd_conv
      apply (intro conjI r(1) refl)
      apply (rule exI[of _ rs])
      by (simp add: bits out r(2)[folded out, unfolded map_map comp_def])
  qed
qed

lemmas wwide_pass_llvm =
  llvm_costed_refinement[OF wwide_pass_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wwide_pass_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.wwide_pass_llvm wfR2_Kwide_pass})
  then () else error "Unexpected oracle in the timed pass over saved centers"
\<close>

end
