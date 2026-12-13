section \<open>Forming the wide node and locating its middle child\<close>
theory Wide_Tables_W
  imports "Mikan_Wide_Order.Split_Buffer_W"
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


context nested_word_ram
begin

abbreviation "wide_limit_call Ty mid \<equiv> wwide_limits Ty D (grid_k Gr.en) (peel_blocks Gr.en mid) (cut_width mid)"

lemma wide_room: "192*H + 512 < max_snat LENGTH('l)"
proof -
  have e: "(H+8)*(H+8)*(H+8) = H*H*H + 24*H*H + 192*H + 512" by algebra
  show ?thesis using word(1)[unfolded e] by linarith
qed

lemma wide_space:
  assumes X: "X \<subseteq> V"
  shows "6*(4*G.vol X)+5 < max_snat LENGTH('l)" "2*G.vol X+1 < max_snat LENGTH('l)"
    "32*G.vol X+1 < max_snat LENGTH('l)" "4*G.vol X < max_snat LENGTH('l)"
proof -
  have x: "G.vol X \<le> H" by (rule bconst_T1[OF bounds(1) order_trans[OF G.vol_mono[OF X subset_refl] Tm]])
  show "6*(4*G.vol X)+5 < max_snat LENGTH('l)" "2*G.vol X+1 < max_snat LENGTH('l)"
    "32*G.vol X+1 < max_snat LENGTH('l)" "4*G.vol X < max_snat LENGTH('l)"
    by (insert wide_room x; linarith)+
qed

lemma layer_count:
  "4*peel_blocks Gr.en mid \<le> grid_k Gr.en"
proof -
  have eq: "4*Gr.Go*grid_count Gr.en = 4*(Gr.Gi*grid_mid_count Gr.en)"
    by (simp only: Gr.nested_widths(3) mult.assoc)
  have step: "grid_mid_count Gr.en \<le> Gr.Gi * grid_mid_count Gr.en"
    "grid_count Gr.en \<le> Gr.Go * grid_count Gr.en"
    by (rule le_trans[OF _ mult_le_mono1[of 1]], simp, simp)+
  show ?thesis by (cases mid)
    (simp only: if_True eq mult_le_mono2[OF step(1)], simp only: if_False mult.assoc mult_le_mono2[OF step(2)])
qed

lemma limits_bound:
  assumes slots: "6*(nl+nr) + 5 < max_snat LENGTH('l)"
  shows "wide_limit_call TYPE('l) mid nl nr arrays \<le>
    SPECT (emb (\<lambda>r. r = supply_limits mid (nl+nr) arrays) (lift_acost (8 *m Kbatch_setup)))"
proof -
  let ?max = "max_snat LENGTH('l)"
  have den: "grid_k Gr.en \<le> H"
    by (rule order_trans[OF _ seed_grid(1)], simp only: L_band, rule mult_le_mono2) simp
  have pos: "grid_k Gr.en \<noteq> 0" by (simp add: capped_count_def)
  have div: "D div grid_k Gr.en + 1 < ?max"
    using div_le_dividend[of D "grid_k Gr.en"] bconst_facts(1)[OF bounds(1)] wide_room by arith
  have thin: "128*grid_k Gr.en < ?max" "512*peel_blocks Gr.en mid < ?max"
    using wide_room den layer_count[of mid] by linarith+
  have n: "nl+nr < ?max" "512 < ?max" "nl+nr+1 < ?max" "2*(nl+nr) < ?max" "2*(nl+nr)+1 < ?max"
    using slots wide_room by (simp only: distrib_left; arith)+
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


context nested_word_ram
begin

lemma grid_path_length:
  assumes p: "cut_path (grid_recorded X e) A cs U" and A: "A \<subseteq> V"
  shows "length cs + G.vol U \<le> G.vol A"
  using p A
proof (induction cs arbitrary: A)
  case Nil then show ?case by simp
next
  case (Cons z cs)
  let ?R = "after_wide_cut A (Some z)"
  have first: "grid_recorded X e A z" and tail: "cut_path (grid_recorded X e) ?R cs U"
    using Cons.prems by simp_all
  have pos: "0 < G.vol (A-?R)" using first unfolding grid_recorded_def wide_receipt_def Let_def by blast
  have lt: "G.vol ?R < G.vol A" using pos unfolding G.vol_diff[OF after_wide_sub Cons.prems(2)] by simp
  show ?case using Cons.IH[OF tail subset_trans[OF after_wide_sub Cons.prems(2)]] lt by simp
qed

lemma stored_points:
  assumes hist: "stored_history A cs ts U" and A: "A \<subseteq> V"
  shows "point_sum ts + 16*G.vol U \<le> 16*G.vol A"
  using hist A
proof (induction rule: stored_history.induct)
  case (start A) then show ?case by simp
next
  case (extend A cs ts U z t)
  let ?R = "after_wide_cut U (Some z)"
  note UV = subset_trans[OF history_size(2)[OF extend.hyps(1)] extend.prems]
  have bal: "G.vol U = G.vol (U-?R) + G.vol ?R"
    using G.vol_mono[OF after_wide_sub UV, of "Some z"] G.vol_diff[OF after_wide_sub UV, of "Some z"] by arith
  have size: "point_count t \<le> 16 * G.vol (U-?R)" using extend.hyps(2) unfolding stored_cut_def by blast
  show ?case using extend.IH[OF extend.prems] size bal
    by (simp only: map_append list.map sum_list_append sum_list.Cons sum_list.Nil; linarith)
qed

lemma cuts_count: "length (cuts_in True ts) + length (cuts_in False ts) = length ts"
  by (induction ts) (auto split: if_splits)

lemma cuts_points: "point_sum (cuts_in True ts) + point_sum (cuts_in False ts) = point_sum ts"
  by (induction ts) (auto simp: add_ac split: if_splits)

end
end
