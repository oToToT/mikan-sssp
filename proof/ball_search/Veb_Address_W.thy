section \<open>Word operations on the integer set\<close>
theory Veb_Address_W
  imports "Mikan_Reader.Separate_Grids_W" "Mikan_Grid_Model.Aligned_Queue"
begin

hide_const (open) Correctness.cost

text \<open>We charge each operation a multiple of a single cost vector.
  The coefficient counts instructions along a path, including calls.
  A node needs no pointers. All offsets refer to the original array.\<close>

definition Kveb :: "(char list,nat) acost" where
  "Kveb = cost ''icmp_eq'' 1 + cost ''and'' 1 + cost ''if'' 1 + cost ''add'' 1 +
     cost ''sub'' 1 + cost ''mul'' 1 + cost ''udiv'' 1 + cost ''shl'' 1 +
     cost ''or'' 1 + cost ''icmp_slt'' 1 + cost ''call'' 1 + mop_array_nth_cost +
     mop_array_upd_cost + cost ''xor'' 1"

lemma wfR2_Kveb: "wfR2 Kveb" by (simp add: Kveb_def)

lemma Kveb_ops:
  "cost ''icmp_eq'' 1 \<le> Kveb" "cost ''and'' 1 \<le> Kveb" "cost ''if'' 1 \<le> Kveb"
  "cost ''add'' 1 \<le> Kveb" "cost ''sub'' 1 \<le> Kveb" "cost ''mul'' 1 \<le> Kveb"
  "cost ''udiv'' 1 \<le> Kveb" "cost ''shl'' 1 \<le> Kveb" "cost ''or'' 1 \<le> Kveb"
  "cost ''icmp_slt'' 1 \<le> Kveb" "cost ''call'' 1 \<le> Kveb" "mop_array_nth_cost \<le> Kveb"
  "mop_array_upd_cost \<le> Kveb" "cost ''xor'' 1 \<le> Kveb"
  unfolding Kveb_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemmas vcmp = specc2_K[OF Kveb_ops(1)]
lemmas vadd = specc2_K[OF Kveb_ops(4)]
lemmas vsub = specc2_K[OF Kveb_ops(5)]
lemmas vmul = specc2_K[OF Kveb_ops(6)]
lemmas vdiv = specc2_K[OF Kveb_ops(7)]
lemmas vif = mif_K[OF _ _ Kveb_ops(3)]
lemmas vnth = nth_K[OF _ Kveb_ops(12)]
lemmas vstore = spec_oneK[OF array_upd_spec Kveb_ops(13)]

abbreviation "vcost x n \<equiv> SPECT (emb (\<lambda>r. r = x) (lift_acost (n *m Kveb)))"

end
