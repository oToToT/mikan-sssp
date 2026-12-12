section \<open>Visiting the table of residual children in LLVM\<close>
theory Deep_Seek_Loop
  imports Deep_Route_W "Mikan_Deep_RAM.Deep_Seek"
begin

type_synonym seek_table = "(nat list \<times> nat) option list"
type_synonym 'a seek_in = "nat list \<times> nat \<times> nat \<times> nat \<times> 'a"
type_synonym 'a seek_out = "bool \<times> nat \<times> 'a"
type_synonym 'a seek_loop = "bool \<times> nat \<times> seek_table \<times> 'a"

abbreviation "seek_table_assn TY \<equiv> eoarray_assn (vs_assn TY \<times>\<^sub>a wbcw TY)"
abbreviation "seek_in_assn TY A \<equiv> vs_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a A"
abbreviation "seek_out_assn TY A \<equiv> bool1_assn \<times>\<^sub>a wbcw TY \<times>\<^sub>a A"
abbreviation "seek_loop_assn TY A \<equiv> bool1_assn \<times>\<^sub>a wbcw TY \<times>\<^sub>a seek_table_assn TY \<times>\<^sub>a A"

definition wseek_step :: "('a seek_in \<Rightarrow> ('a seek_out,ecost) nrest) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    'a seek_loop \<Rightarrow> ('a seek_loop,ecost) nrest" where
  "wseek_step H fk sc i x = (case x of (seen,first,ks,W) \<Rightarrow> doN {
    ((vs,e),ks) \<leftarrow> mop_oarray_extract ks i;
    (found,s,W) \<leftarrow> H (vs,e,fk,sc,W);
    MIf seen (RETURN (seen,first,ks,W)) (RETURN (found,s,ks,W)) })"

definition wseek_list :: "'l::len2 itself \<Rightarrow> ('a seek_in \<Rightarrow> ('a seek_out,ecost) nrest) \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> seek_table \<Rightarrow> 'a \<Rightarrow> ('a seek_out,ecost) nrest" where
  "wseek_list TY H fk sc n ks W = doN {
    (seen,s,ks,W) \<leftarrow> wfor TY 0 n (wseek_step H fk sc) (False,0,ks,W);
    mop_oarray_free ks;
    RETURN (seen,s,W) }"

context
  fixes H :: "'a seek_in \<Rightarrow> ('a seek_out,ecost) nrest" and HI
  fixes A :: "'a \<Rightarrow> 'b::llvm_rep \<Rightarrow> assn"
  assumes H_rule [sepref_fr_rules]:
    "(HI, PR_CONST H) \<in> (seek_in_assn TYPE('l::len2) A)\<^sup>d \<rightarrow>\<^sub>a seek_out_assn TYPE('l) A"
begin

sepref_register "PR_CONST H" "wseek_step H" "wseek_list TYPE('l::len2) H"

sepref_def wseek_step_impl is "uncurry3 (PR_CONST (wseek_step H))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
       *\<^sub>a (seek_loop_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a seek_loop_assn TYPE('l) A"
  unfolding PR_CONST_def wseek_step_def
  apply (subst PR_CONST_def[of H, symmetric])
  by sepref

sepref_def wseek_list_impl is "uncurry4 (PR_CONST (wseek_list TYPE('l::len2) H))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
       *\<^sub>a (seek_table_assn TYPE('l))\<^sup>d *\<^sub>a A\<^sup>d \<rightarrow>\<^sub>a seek_out_assn TYPE('l) A"
  unfolding PR_CONST_def wseek_list_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

end

abbreviation "seek_answer seen s \<equiv> if seen then Some s else None"

definition seek_rel where
  "seek_rel R m x \<longleftrightarrow> (case m of (seen,s,w) \<Rightarrow> fst x = seek_answer seen s \<and> R w (snd x))"

lemma seek_cat:
  "fst (tval (rseek_list h (xs@ys) W)) = (case fst (tval (rseek_list h xs W)) of
       None \<Rightarrow> fst (tval (rseek_list h ys (snd (tval (rseek_list h xs W))))) | Some s \<Rightarrow> Some s)"
  "snd (tval (rseek_list h (xs@ys) W)) = snd (tval (rseek_list h ys (snd (tval (rseek_list h xs W)))))"
  "ttime (rseek_list h (xs@ys) W) + 1 =
     ttime (rseek_list h xs W) + ttime (rseek_list h ys (snd (tval (rseek_list h xs W))))"
  by (induction xs arbitrary: W) (simp_all add: add_ac split: option.split)

abbreviation "seek_prefix h ks W i \<equiv> rseek_list h (take i ks) W"
abbreviation "seek_at h ks W i \<equiv> h (fst (ks!i)) (snd (ks!i)) (snd (tval (seek_prefix h ks W i)))"

lemma seek_inc:
  assumes i: "i < length ks"
  shows "fst (tval (seek_prefix h ks W (Suc i))) =
     (case fst (tval (seek_prefix h ks W i)) of None \<Rightarrow> fst (tval (seek_at h ks W i)) | Some s \<Rightarrow> Some s)"
    "snd (tval (seek_prefix h ks W (Suc i))) = snd (tval (seek_at h ks W i))"
    "ttime (seek_prefix h ks W (Suc i)) = ttime (seek_prefix h ks W i) + ttime (seek_at h ks W i) + 1"
  using seek_cat[of h "take i ks" "[ks!i]" W]
  by (simp_all add: take_Suc_conv_app_nth[OF i] split: option.splits)

definition Kseek :: "(char list,nat) acost" where
  "Kseek = Kroute + Kwbshape + Kflat_row + Kouter_drop + cost ''if'' 1 + cost ''call'' 1"

lemma wfR2_Kseek: "wfR2 Kseek"
  unfolding Kseek_def by (simp add: wfR2_Kroute wfR2_Kwbshape wfR2_Kflat_row wfR2_Kouter_drop)

lemma Kseek_parts:
  "Kroute \<le> Kseek" "Kshape_sized \<le> Kseek" "Kflat_row \<le> Kseek" "Kouter_drop \<le> Kseek"
  "cost ''if'' 1 \<le> Kseek" "cost ''call'' 1 \<le> Kseek" "mop_array_nth_cost \<le> Kseek"
  "for_it_cost \<le> Kseek" "for_exit_cost \<le> Kseek"
  unfolding Kseek_def Kwbshape_def Kouter_drop_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma seek_prefix_time:
  assumes j: "j \<le> length ks"
  shows "sum_list (map (\<lambda>i. 12 * ttime (seek_at h ks W i) + 2 + 1) [0..<j]) + 1
      \<le> 12 * ttime (seek_prefix h ks W j)"
  using j
proof (induction j)
  case 0 then show ?case by simp
next
  case (Suc j)
  have i: "j < length ks" using Suc.prems by simp
  have step: "a + 1 \<le> 12 * b \<Longrightarrow> a + ((12 * x + 2 + 1) + 0) + 1 \<le> 12 * (b + x + 1)"
    for a b x :: nat by presburger
  show ?case using Suc.IH[OF less_imp_le[OF i]]
    apply (simp only: upt_Suc_append[OF zero_le] map_append sum_list_append seek_inc(3)[OF i]
      list.map sum_list.Cons sum_list.Nil)
    by (rule step)
qed

definition seek_inv where
  "seek_inv R h ks W i x \<longleftrightarrow> (case x of (seen,s,rows,w) \<Rightarrow>
    rows = replicate i None @ drop i (map Some ks) \<and>
    seek_rel R (seen,s,w) (tval (seek_prefix h ks W i)))"

lemma wseek_step_cost:
  assumes i: "i < length ks" and inv: "seek_inv R h ks W i x"
    and call: "\<And>wm. R wm (snd (tval (seek_prefix h ks W i))) \<Longrightarrow>
       H (fst (ks!i), snd (ks!i),fk,sc,wm) \<le>
        SPECT (emb (\<lambda>y. seek_rel R y (tval (seek_at h ks W i)))
          (lift_acost ((12 * ttime (seek_at h ks W i)) *m Kseek)))"
  shows "wseek_step H fk sc i x \<le> SPECT (emb (seek_inv R h ks W (Suc i))
      (lift_acost ((12 * ttime (seek_at h ks W i) + 2) *m Kseek)))"
proof -
  obtain seen s rows wm where x: "x = (seen,s,rows,wm)" by (cases x) auto
  let ?rows = "map Some ks"
  have j: "i < length ?rows" using i by simp
  note E = rnone_step[OF j]
  have r: "rows = replicate i None @ drop i ?rows"
      and first: "fst (tval (seek_prefix h ks W i)) = seek_answer seen s"
      and w: "R wm (snd (tval (seek_prefix h ks W i)))"
    using inv by (simp_all add: x seek_inv_def seek_rel_def)
  have at: "i < length rows" "rows!i \<noteq> None" "the (rows!i) = (fst (ks!i),snd (ks!i))"
    using E j i by (simp_all add: r)
  note get = extract_K[OF at(1,2) Kseek_parts(7), unfolded at(3)]
  have upd: "rows[i:=None] = replicate (Suc i) None @ drop (Suc i) ?rows" by (simp only: r E)
  show ?thesis unfolding wseek_step_def x prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF get], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF call[OF w]])
     apply (simp only: case_prod_beta)
     apply (rule mif_K[OF _ _ Kseek_parts(5), where n=0])
      apply (rule spec_retK)
      apply (simp add: seek_inv_def seek_rel_def split_beta upd seek_inc[OF i] first)
     apply (rule spec_retK)
     apply (simp add: seek_inv_def seek_rel_def split_beta upd seek_inc[OF i] first)
    by simp
qed

lemma wseek_list_cost:
  assumes n: "length ks < max_snat LENGTH('l::len2)" and rel: "R wm W"
    and call: "\<And>i m. i < length ks \<Longrightarrow> R m (snd (tval (seek_prefix h ks W i))) \<Longrightarrow>
       H (fst (ks!i),snd (ks!i),fk,sc,m) \<le> SPECT
         (emb (\<lambda>y. seek_rel R y (tval (seek_at h ks W i)))
           (lift_acost ((12 * ttime (seek_at h ks W i)) *m Kseek)))"
  shows "wseek_list TYPE('l) H fk sc (length ks) (map Some ks) wm \<le>
    SPECT (emb (\<lambda>y. seek_rel R y (tval (rseek_list h ks W)))
      (lift_acost ((12 * ttime (rseek_list h ks W)) *m Kseek)))"
proof -
  let ?n = "length ks" and ?I = "seek_inv R h ks W"
  let ?c = "\<lambda>i. 12 * ttime (seek_at h ks W i) + 2"
  let ?loop = "wfor TYPE('l) 0 ?n (wseek_step H fk sc) (False,0,map Some ks,wm)"
  have loop: "?loop \<le> SPECT (emb (?I ?n)
      (lift_acost ((sum_list (map (\<lambda>i. ?c i + 1) [0..<?n]) + 1) *m Kseek)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>i. ?c i *m Kseek"])
    show "?I 0 (False,0,map Some ks,wm)" by (simp add: seek_inv_def seek_rel_def rel)
    show "wfR2 (?c i *m Kseek)" for i by (rule wfR2_costmult[OF wfR2_Kseek])
    show "for_exit_cost \<le> Kseek" by (rule Kseek_parts(9))
    show "?c i *m Kseek + for_it_cost \<le> (?c i + 1) *m Kseek" for i
      by (subst costmult_add_left, rule acost_add_mono_nat[OF acost_le_refl])
         (simp only: costmult_one Kseek_parts(8))
  next
    fix i x assume "0 \<le> i" and i: "i < ?n" and inv: "?I i x"
    show "wseek_step H fk sc i x \<le> SPECT (emb (?I (Suc i)) (lift_acost (?c i *m Kseek)))"
      by (rule wseek_step_cost[OF i inv]) (erule call[OF i])
  qed
  have free: "set (replicate ?n (None :: (nat list \<times> nat) option)) \<subseteq> {None}"
    by (simp add: set_replicate_conv_if)
  show ?thesis unfolding wseek_list_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF loop])
     apply (simp only: seek_inv_def case_prod_beta take_all length_map drop_map drop_all list.map append_Nil2)
     apply (elim conjE)
     apply (rule spec_bindK[OF oarray_free_K[OF free]])
     apply (rule spec_retK[where n=0])
     apply assumption
    using seek_prefix_time[where j="?n" and h=h and W=W and ks=ks, OF order_refl] by simp
qed

context band_ram
begin

lemma seek_prefix_ok:
  assumes i: "i < length ks"
    and child: "\<And>xs e Y. (xs,e) \<in> set ks \<Longrightarrow> rws_ok Y \<Longrightarrow>
      wmag B (xws Y) \<Longrightarrow> ep (xws Y) + ttime (h xs e Y) \<le> B \<Longrightarrow> seek_safe B Y (h xs e Y)"
    and W: "rws_ok W" "wmag B (xws W)" "ep (xws W) + ttime (rseek_list h ks W) \<le> B"
  defines "Y \<equiv> snd (tval (seek_prefix h ks W i))"
  shows "rws_ok Y" "wmag B (xws Y)" "ep (xws Y) + ttime (seek_at h ks W i) \<le> B"
proof -
  have cost: "ttime (seek_prefix h ks W i) + ttime (seek_at h ks W i) \<le> ttime (rseek_list h ks W)"
    using seek_cat(3)[of h "take (Suc i) ks" "drop (Suc i) ks" W]
    by (simp only: append_take_drop_id seek_inc(3)[OF i]; arith)
  have prefix: "seek_safe B W (seek_prefix h ks W i)"
    apply (rule seek_list_safe[OF _ W(1,2)])
     apply (rule child)
        apply (erule subsetD[OF set_take_subset])
       apply assumption+
    using W(3) cost by arith
  show "rws_ok Y" "wmag B (xws Y)" unfolding Y_def using prefix unfolding seek_safe_def by blast+
  show "ep (xws Y) + ttime (seek_at h ks W i) \<le> B" unfolding Y_def
    using prefix cost W(3) unfolding seek_safe_def by arith
qed

end

end
