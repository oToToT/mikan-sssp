section \<open>Charging the call and the last store\<close>
theory Veb_Call_W
  imports Veb_Rec_W
begin

lemma vcall:
  assumes body: "m \<le> vcost y n"
  shows "NREST.consume m (cost ''call'' 1) \<le> vcost y (1+n)"
proof -
  have price: "NREST.consume m (cost ''call'' 1) \<le>
      SPECT (emb (\<lambda>r. r=y) (lift_acost (cost ''call'' 1 + n *m Kveb)))"
    unfolding lift_acost_propagate lift_acost_cost one_enat_def
    by (subst consume_emb[symmetric])
       (rule consume_mono_ecost[OF order_refl body[unfolded lift_acost_propagate lift_acost_cost one_enat_def]])
  show ?thesis
    by (rule spec_weaken[OF price], subst costmult_add_left,
        rule acost_add_mono_nat[OF _ acost_le_refl]) (simp only: costmult_one Kveb_ops(11))
qed

lemma vslot_index:
  assumes rep: "vrep z p w S a" and x: "x < 2^w"
  shows "vslot p w x < length a"
  by (rule less_le_trans[OF vslot_safe(2)[OF x vrep_data(1)[OF rep]] vrep_data(3)[OF rep]])

lemma vrep_fit:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a"
  shows "2^w < max_snat LENGTH('l)"
  using vrep_data(2)[OF rep] fit by linarith

end
