section \<open>Forming the wide node and locating its middle child\<close>
theory Batch_Wide_W
  imports Batch_Arrays_W
begin

text \<open>Keep the index of the remainder. Its distances will come
  from the inner node, so this slot must be skipped when issuing
  recursive requests for the wide children.\<close>

definition wwide_limits :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   nat \<Rightarrow> nat \<Rightarrow> wide_slots \<Rightarrow> (wsized_node,ecost) nrest" where
  "wwide_limits TY D den num peel nl nr slots = (case slots of (ks,os) \<Rightarrow> doN {
     ASSERT (nl+nr < max_snat LENGTH('l) \<and> 512 < max_snat LENGTH('l));
     m \<leftarrow> SPECc2 ''add'' (+) nl nr;
     ASSERT (m+1 < max_snat LENGTH('l) \<and> 2 * m < max_snat LENGTH('l) \<and> 2 * m+1 < max_snat LENGTH('l));
     nk \<leftarrow> SPECc2 ''add'' (+) m 1;
     twice \<leftarrow> SPECc2 ''mul'' (*) 2 m;
     no \<leftarrow> SPECc2 ''add'' (+) twice 1;
     ASSERT (den \<noteq> 0);
     a \<leftarrow> SPECc2 ''udiv'' (div) D den;
     ASSERT (a+1 < max_snat LENGTH('l) \<and> 128*den < max_snat LENGTH('l) \<and> 512*num < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''add'' (+) a 1;
     bi \<leftarrow> SPECc2 ''mul'' (*) 128 den;
     bo \<leftarrow> SPECc2 ''mul'' (*) 512 num;
     RETURN (nk,no,ks,t,bi,os,peel,bo) })"

sepref_register "wwide_limits TYPE('l::len2)"

sepref_def wwide_limits_impl is "uncurry6 (PR_CONST (wwide_limits TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wide_slots_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsized_node_assn TYPE('l)"
  unfolding PR_CONST_def wwide_limits_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

type_synonym wwide_node = "nat \<times> wsized_node \<times> bool list \<times> nat list option list"
abbreviation "wwide_node_assn TY \<equiv> wbcw TY \<times>\<^sub>a wsized_node_assn TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a bk_assn TY"

definition wassemble_wide :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> wcollected \<Rightarrow> nat list option list \<Rightarrow> (wwide_node,ecost) nrest" where
  "wassemble_wide TY D d den num peel Ps np y bk = (case y of (ua,T,(nl,ls),(nr,rs)) \<Rightarrow> doN {
     (slots,bk) \<leftarrow> wmake_arrays TY d Ps np ua (nl,ls) (nr,rs) bk;
     node \<leftarrow> wwide_limits TY D den num peel nl nr slots;
     RETURN (nl,node,ua,bk) })"

sepref_register "wassemble_wide TYPE('l::len2)"

sepref_def wassemble_wide_impl is "uncurry8 (PR_CONST (wassemble_wide TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wcollected_assn TYPE('l))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wwide_node_assn TYPE('l)"
  unfolding PR_CONST_def wassemble_wide_def by sepref_solver

definition Kassemble :: "(char list,nat) acost" where "Kassemble = Kshape0 + Kbatch_setup"
lemma wfR2_Kassemble: "wfR2 Kassemble" by (simp add: Kassemble_def wfR2_Kbatch_setup wfR2_Kshape0)
lemma assemble_parts: "Kshape0 \<le> Kassemble" "Kbatch_setup \<le> Kassemble"
  unfolding Kassemble_def by (rule acost_le_add_nat, rule acost_le_add_left)

context band_ram
begin

abbreviation "limits_at TY \<equiv> wwide_limits TY D (batch_k e_pass) (batch_count e_pass) (batch_w e_pass)"
abbreviation "wide_at TY Ps \<equiv> wassemble_wide TY D d (batch_k e_pass) (batch_count e_pass)
  (batch_w e_pass) Ps (length Ps)"

lemma limits_bound:
  assumes C: "bconst B" and b: "6 \<le> b" and M: "0 < M" "M \<le> Tm"
    and slots: "nl+nr \<le> 4*M"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)"
  shows "limits_at TYPE('l) nl nr arrays \<le>
    SPECT (emb (\<lambda>r. r = supply_limits (nl+nr) arrays) (lift_acost (8 *m Kbatch_setup)))"
proof -
  let ?max = "max_snat LENGTH('l)"
  have high: "512*B+512 < ?max"
  proof -
    have eq: "(2*B+10)*(2*B+10)*(2*B+10) = 8*B*B*B + 120*B*B + 600*B + 1000" by algebra
    show ?thesis using fit[unfolded eq] by linarith
  qed
  note L = batch_reader_bounds[OF C b M]
  have den: "batch_k e_pass \<le> B"
    by (rule order_trans[OF mult_le_mono2 L(3)]) simp
  have pos: "batch_k e_pass \<noteq> 0" using B.params_pos(1) by (simp add: capped_count_def)
  have div: "D div batch_k e_pass + 1 < ?max"
    using div_le_dividend[of D "batch_k e_pass"] bconst_facts(1)[OF C] high by arith
  have thin: "128*batch_k e_pass < ?max" "512*batch_count e_pass < ?max" using high den L(2) by linarith+
  have n: "nl+nr < ?max" "512 < ?max" "nl+nr+1 < ?max" "2*(nl+nr) < ?max" "2*(nl+nr)+1 < ?max"
    unfolding distrib_left by (insert slots high L(5)[unfolded distrib_left]; linarith)+
  show ?thesis unfolding wwide_limits_def case_prod_unfold
    apply (rule spec_assertK[OF conjI[OF n(1,2)]])
    apply (rule spec_moreK)
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(2)]], hypsubst)
    apply (rule spec_assertK[OF conjI[OF n(3) conjI[OF n(4,5)]]])
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(8)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(2)]], hypsubst)
    apply (rule spec_assertK[OF pos])
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(7)]], hypsubst)
    apply (rule spec_assertK[OF conjI[OF div conjI[OF thin]]])
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(8)]], hypsubst)+
    apply (rule spec_retK[where n=0], simp)
    by simp
qed

end


context band_ram
begin

lemma path_length:
  assumes p: "cut_path (recorded X e) A cs U" and A: "A \<subseteq> V"
  shows "length cs + G.vol U \<le> G.vol A"
  using p A
proof (induction cs arbitrary: A)
  case Nil then show ?case by simp
next
  case (Cons z cs)
  let ?R = "after_wide_cut A (Some z)"
  have first: "recorded X e A z" and tail: "cut_path (recorded X e) ?R cs U"
    using Cons.prems by simp_all
  have pos: "0 < G.vol (A-?R)" using first unfolding recorded_def wide_receipt_def Let_def by blast
  have lt: "G.vol ?R < G.vol A" using pos unfolding G.vol_diff[OF after_wide_sub Cons.prems(2)] by simp
  show ?case using Cons.IH[OF tail subset_trans[OF after_wide_sub Cons.prems(2)]] lt by simp
qed

lemma wide_space:
  assumes C: "bconst B" and X: "X \<subseteq> V"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)"
  shows "6*(4*G.vol X)+5 < max_snat LENGTH('l)" "2*G.vol X+1 < max_snat LENGTH('l)"
proof -
  have high: "512*B+512 < max_snat LENGTH('l)"
  proof -
    have eq: "(2*B+10)*(2*B+10)*(2*B+10) = 8*B*B*B + 120*B*B + 600*B + 1000" by algebra
    show ?thesis using fit[unfolded eq] by linarith
  qed
  have x: "G.vol X \<le> B" by (rule bconst_T1[OF C order_trans[OF G.vol_mono[OF X subset_refl] Tm]])
  show "6*(4*G.vol X)+5 < max_snat LENGTH('l)" "2*G.vol X+1 < max_snat LENGTH('l)"
    by (insert high x; linarith)+
qed

abbreviation "wide_index ts \<equiv> length (cuts_in True ts)"
abbreviation "wide_table ts U \<equiv> supply_limits (length ts) (packed_batch ts U)"
abbreviation "wide_result ts U ua bk \<equiv> (wide_index ts,wide_table ts U,ua,map Some bk)"

theorem assemble_bound:
  assumes X: "X \<subseteq> V" and M: "0 < G.vol X" and b: "6 \<le> b"
    and ps: "sorted_wrt (<) Ps" "set Ps = X"
    and hist: "stored_history X cs ts U" and path: "cut_path (recorded X e_pass) X cs U"
    and st: "collected (4*G.vol X) U ts y" and init: "emptied N bk"
    and C: "bconst B" and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)"
  shows "wide_at TYPE('l) Ps y (map Some bk) \<le>
    SPECT (emb (\<lambda>r. r = wide_result ts U (fst y) bk) (lift_acost ((206*G.vol X+38) *m Kassemble)))"
proof -
  let ?n = "4*G.vol X"
  let ?nl = "length (cuts_in True ts)"
  let ?nr = "length (cuts_in False ts)"
  have size: "length ts \<le> ?n" using history_size(1)[OF hist] path_length[OF path X] by arith
  have count: "?nl + ?nr = length ts" using cut_split_length[of ts] by simp
  have room: "?nl + ?nr \<le> ?n" using count size by simp
  obtain ua where y: "y = (ua,G.vol U,cut_buffer ?n (cuts_in True ts),cut_buffer ?n (cuts_in False ts))"
    and mask: "wide_mask U ua" using st unfolding collected_def by (cases y) auto
  note tab = make_arrays_bound[OF X ps hist size mask init wide_space[OF C X fit]]
  note lim = limits_bound[OF C b M order_trans[OF G.vol_mono[OF X subset_refl] Tm] room fit,
      where arrays="packed_batch ts U", unfolded count]
  have cost: "wide_list_limit X ?n + (8+0) \<le> 206*G.vol X+38" by linarith
  show ?thesis unfolding wassemble_wide_def y prod.case fst_conv
    apply (rule spec_moreK[OF _ cost])
    apply (rule spec_bindK[OF spec_weaken[OF tab costmult_mono_right[OF assemble_parts(1)]]], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF spec_weaken[OF lim costmult_mono_right[OF assemble_parts(2)]]])
    by (rule spec_retK) simp
qed

lemmas wassemble_wide_llvm =
  llvm_costed_refinement[OF wassemble_wide_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] assemble_bound]

end

end
