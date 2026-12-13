section \<open>Running and releasing a complete sequence of divisions\<close>
theory Drive_Node_W
  imports "Mikan_Split_Node.Split_Node_W"
begin
hide_const (open) Correctness.cost

type_synonym wdrive_cfg = "nat \<times> wbatch_config \<times> wwide_cfg"
abbreviation "drive_cfg_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbatch_config_assn TY \<times>\<^sub>a wwide_cfg_assn TY"

definition wdrive_node :: "'l::len2 itself \<Rightarrow> wdrive_cfg \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> seek_ws \<Rightarrow>
    wwide_ws \<Rightarrow> (wshape_args \<times> seek_ws \<times> wwide_ws,ecost) nrest" where
  "wdrive_node TY cfg Ps np M work ws = (case cfg of (levels,bc,wc) \<Rightarrow> doN {
     (n,v,bk) \<leftarrow> wopen_wide TY Ps np M ws;
     (z,work) \<leftarrow> wdriver TY levels bc (v,work);
     (args,ws) \<leftarrow> wclose_wide TY wc Ps np n z bk;
     RETURN (args,work,ws) })"

sepref_register "wdrive_node TYPE('l::len2)"

sepref_def wdrive_node_impl is "uncurry5 (PR_CONST (wdrive_node TYPE('l::len2)))"
  :: "(drive_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (seek_ws_assn TYPE('l))\<^sup>d *\<^sub>a (wide_ws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a shape_args_assn TYPE('l) \<times>\<^sub>a seek_ws_assn TYPE('l) \<times>\<^sub>a wide_ws_assn TYPE('l)"
  unfolding PR_CONST_def wdrive_node_def by sepref_solver

definition Kdrive_node :: "(char list,nat) acost" where
  "Kdrive_node = Ksplit_start + (Kdriver Kbuild_division + Ksplit_close)"
lemma drive_parts:
  "Ksplit_start \<le> Kdrive_node" "Kdriver Kbuild_division \<le> Kdrive_node" "Ksplit_close \<le> Kdrive_node"
  "Kbuild_division \<le> Kdrive_node" "Kbatch_setup \<le> Kdrive_node"
  unfolding Kdrive_node_def
  by (fast intro: driver_parts split_start_parts acost_le_add_left_trans acost_le_add_right_trans acost_le_refl)+
lemma wfR2_Kdrive_node: "wfR2 Kdrive_node"
  by (simp add: Kdrive_node_def wfR2_Ksplit_start wfR2_Kdriver wfR2_Kbuild_division wfR2_Ksplit_close)

context nested_word_ram
begin

abbreviation "drive_time X \<equiv> opening_time X + (driver_limit X + closing_time X)"
abbreviation "drive_cfg X \<equiv> (run_depth Gr.tn,batch_cfg X,wide_cfg)"
abbreviation "after_drive X p \<equiv> (\<lambda>(args,work,ws). complete_shape X args \<and>
       build_memory X Gr.tn (p+drive_time X) work \<and> batch_free (p+drive_time X) ws)"

lemma drive_limits:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and on: "enabled X"
  shows "used_divisions X \<le> drive_time X" "72*G.vol X \<le> drive_time X"
    "epochs_for (grid_pass_list X Gr.en) \<le> drive_time X"
    "drive_time X \<le> 80000577 * (Gr.tn * G.vol X)"
proof -
  have m: "1\<le>G.vol X" by (rule order_trans[OF _ on]) simp
  have t: "G.vol X \<le> Gr.tn * G.vol X"
    using mult_le_mono1[of 1 Gr.tn "G.vol X"] by simp
  show "used_divisions X \<le> drive_time X"
    using driver_bill_closed[OF X inv on] by linarith
  show "72*G.vol X \<le> drive_time X" by linarith
  then show "epochs_for (grid_pass_list X Gr.en) \<le> drive_time X" using driver_room(2)[OF X inv] by arith
  show "drive_time X \<le> 80000577 * (Gr.tn * G.vol X)"
    unfolding mult.assoc[of 80000000] using m t by linarith
qed

lemma drive_close:
  assumes X: "X\<subseteq>V" and inv: "call_inv E c X d" and on: "enabled X"
    and y: "driver_result (wide_capacity X) X p (build_memory X Gr.tn (p+used_divisions X)) (z,work)"
    and bs: "emptied N bs"
  shows "doN { (args,ws) \<leftarrow> wclose_wide TYPE('l) wide_cfg (scheduled_vertices X)
      (length (scheduled_vertices X)) (wide_capacity X) z (map Some bs);
      RETURN (args,work,ws) } \<le> SPECT (emb (after_drive X p)
        (lift_acost (closing_time X *m Kdrive_node)))"
proof -
  note close = spec_weaken[OF close_wide_bound[OF X inv on y bs] costmult_mono_right[OF drive_parts(3)]]
  note lim = drive_limits[OF X inv on]
  have old: "build_memory X Gr.tn (p+used_divisions X) work"
    using y unfolding driver_done_def by (auto split: prod.splits)
  note now = walk_memory_mono[OF old add_left_mono[OF lim(1), of p]]
  show ?thesis
    apply (rule spec_bindK[OF close, where b=0, unfolded add_0_right])
    apply (simp only: split_paired_all prod.case)
    apply (rule spec_retK)
    apply (simp only: prod.case)
    by (blast intro: now auxiliary_later[OF add_left_mono[OF lim(3)]])
qed

lemma drive_main:
  assumes X: "X\<subseteq>V" and inv: "call_inv E c X d" and on: "enabled X"
    and fit: "B < max_snat LENGTH('l)" and cap: "p+drive_time X \<le> B"
    and mem: "build_memory X Gr.tn p w0" and pre: "open_state X p s"
  shows "(case s of (n,v,bk) \<Rightarrow> doN {
        (z,work) \<leftarrow> wdriver TYPE('l) (run_depth Gr.tn) (batch_cfg X) (v,w0);
        (args,ws) \<leftarrow> wclose_wide TYPE('l) wide_cfg (scheduled_vertices X) (length (scheduled_vertices X)) n z bk;
        RETURN (args,work,ws) }) \<le> SPECT (emb (after_drive X p)
         (lift_acost ((driver_limit X + closing_time X) *m Kdrive_node)))"
proof -
  obtain pa qa env bs where s: "s=(wide_capacity X,((remaining_array X,True,(0,0,vacant_node),pa,qa),env),map Some bs)"
    and ok: "zeroed pa" "zeroed qa" "collected (wide_capacity X) X [] (fst env)"
      "auxiliary_ok p (snd env)" "emptied N bs"
    using pre unfolding open_state_def by blast
  have bud: "p + 72*G.vol X \<le> B" "p+driver_limit X \<le> B"
    using drive_limits(2)[OF X inv on] cap by linarith+
  note l = listed_region[OF X]
  note run = wdriver_closed[OF X inv on fit wide_space(4)[OF X] l(2,1) ok(1-4) mem order_refl bud]
  show ?thesis unfolding s prod.case l(3)[symmetric]
    apply (rule spec_bindK[OF spec_weaken[OF run costmult_mono_right[OF drive_parts(2)]]])
    by (simp only: split_paired_all prod.case, rule drive_close[OF X inv on _ ok(5)], assumption)
qed

theorem drive_node_bound:
  assumes X: "X\<subseteq>V" and inv: "call_inv E c X d" and on: "enabled X"
    and fit: "B < max_snat LENGTH('l)" and cap: "p+drive_time X \<le> B"
    and mem: "build_memory X Gr.tn p w0" and free: "batch_free p ws"
  shows "wdrive_node TYPE('l) (drive_cfg X) (scheduled_vertices X) (length (scheduled_vertices X))
    (G.vol X) w0 ws \<le> SPECT (emb (after_drive X p) (lift_acost (drive_time X *m Kdrive_node)))"
  unfolding wdrive_node_def prod.case
  by (rule spec_bindK[OF spec_weaken[OF open_wide_bound[OF X free] costmult_mono_right[OF drive_parts(1)]]],
      rule drive_main[OF X inv on fit cap mem], assumption)

lemmas drive_node_llvm = llvm_costed_refinement[OF
  wdrive_node_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] drive_node_bound]

ML_val \<open>
 if null (Thm_Deps.all_oracles @{thms drive_node_llvm wfR2_Kdrive_node})
 then () else error "Oracle in a complete sequence of divisions"
\<close>

end

end
