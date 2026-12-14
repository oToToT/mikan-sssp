section \<open>Linear allocation and disposal of all three workspaces\<close>
theory Scratch_Time
  imports "Mikan_Scratch_Alloc.Scratch_Alloc_W" "Mikan_Region_Words.Region_Words"
begin
hide_const (open) Correctness.cost

lemma scratch_release:
  assumes n: "length bs=N" "N < max_snat LENGTH('l::len2)"
  shows "wrelease TYPE('l) vforget 0 N (map Some bs) \<le>
    SPECT (emb (\<lambda>r. r=()) (lift_acost ((N+1) *m Kscratch)))"
proof -
  have len: "N=0+length bs" using n by simp
  note free = wrelease_spec[OF vforget_ret_flat len n(2), unfolded replicate_0 append_Nil n(1)]
  show ?thesis by (rule spec_weaken[OF free costmult_mono_right[OF scratch_parts(3)]])
qed

lemma scratch_buckets:
  assumes n: "n < max_snat LENGTH('l::len2)"
  shows "wonew TYPE('l) n \<le>
    SPECT (emb (\<lambda>r. r=map Some (replicate n [])) (lift_acost ((2*n+2) *m Kscratch)))"
  by (rule spec_weaken[OF wonew_spec[OF n Kgr_parts(1,3,4)] costmult_mono_right[OF scratch_parts(1)]])

lemma layer_new:
  assumes fit: "N < max_snat LENGTH('l::len2)"
  shows "wnew_layer TYPE('l) N \<le> SPECT (emb (layer_clear N) (lift_acost ((5*N+5) *m Kscratch)))"
proof -
  note new = spec_weaken[OF array_new_spec narray_new_K[OF scratch_parts(4)]]
  note lab = spec_weaken[OF wmsetup_labels_spec narray_new_K[OF scratch_parts(4)]]
  show ?thesis unfolding wnew_layer_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF new], hypsubst)+
     apply (rule spec_bindK[OF scratch_buckets[OF fit]], hypsubst)
     apply (rule spec_bindK[OF lab], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp add: layer_clear_def)
    by arith
qed

lemma layer_drop:
  assumes n: "N < max_snat LENGTH('l::len2)" and bits: "layer_clear N W"
  shows "wdrop_layer TYPE('l) N W \<le> SPECT (emb (\<lambda>r. r=()) (lift_acost ((N+1) *m Kscratch)))"
proof -
  obtain sq where W: "W=layer_data N sq" using bits unfolding layer_clear_def by blast
  show ?thesis unfolding W wdrop_layer_def prod.case mop_free_def nres_bind_left_identity
    by (rule scratch_release, simp, rule n)
qed

abbreviation "buffer_price (n::nat) m \<equiv> 20*n+m+22"

context nested_word_ram
begin

lemma bucket_fits: "N<max_snat LENGTH('l)" "vqfits TYPE('l) (vq_sentinel N) (vq_capacity N m)"
    "vq_sentinel N \<le> 2*N"
proof -
  have p: "0<N" using diam card_mono[OF finite_lessThan region] unfolding card_lessThan by arith
  have n: "N\<le>H" using bounds(1) unfolding bconst_def by blast
  have sm: "8*(H+8) \<le> (H+8)*(H+8)*(H+8)"
    by (rule mult_le_mono1, rule order_trans[OF _ calc_grows(1)], simp_all)
  show "N<max_snat LENGTH('l)" "vqfits TYPE('l) (vq_sentinel N) (vq_capacity N m)"
    "vq_sentinel N \<le> 2*N" using n sm word(1) bounds(2) two_power_bits[OF p] unfolding distrib_left by arith+
qed

lemma local_new:
  "wnew_local TYPE('l) N (vq_sentinel N) (vq_capacity N m) \<le>
    SPECT (emb (split_memory 1) (lift_acost (buffer_price N m *m Kscratch)))"
proof -
  note new = spec_weaken[OF array_new_spec narray_new_K[OF scratch_parts(4)]]
  note q = spec_weaken[OF waqinit_spec[OF bucket_fits(2) refl] costmult_mono_right[OF scratch_parts(2)]]
  show ?thesis unfolding wnew_local_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF new], hypsubst)+
     apply (rule spec_bindK[OF scratch_buckets[OF bucket_fits(1)]], hypsubst)
     apply (rule spec_bindK[OF q])
     apply (rule spec_retK[where n=0])
     unfolding split_memory_def scratch_ok_def prod.case
     apply (rule exI[where x=1], intro conjI)
     apply (simp_all add: mask_ok_def marked_def zeroed_def emptied_def)
     apply (rule exI[where x="replicate N []"], simp)
    using bucket_fits(3) by arith
qed

lemma batch_new:
  assumes rows: "usable_rows rows"
  shows "wnew_batch TYPE('l) N (Suc (Suc N)) (vq_sentinel N) (vq_capacity N m) rows \<le>
    SPECT (emb (batch_free 1) (lift_acost (buffer_price N m *m Kscratch)))"
proof -
  note new = spec_weaken[OF array_new_spec narray_new_K[OF scratch_parts(4)]]
  note q = spec_weaken[OF waqinit_spec[OF bucket_fits(2) refl] costmult_mono_right[OF scratch_parts(2)]]
  show ?thesis unfolding wnew_batch_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF new], hypsubst)+
     apply (rule spec_bindK[OF scratch_buckets[OF bucket_fits(1)]], hypsubst)
     apply (rule spec_bindK[OF q])
     apply (rule spec_retK[where n=0])
     unfolding auxiliary_ok_def prod.case
     apply (simp add: wide_mask_def zeroed_def rows emptied_def del: replicate_Suc)
     apply (intro conjI)
      apply (rule exI[where x=1], simp)
     apply (rule exI[where x="replicate N []"], simp)
    using bucket_fits(3) by arith
qed

lemma local_drop:
  assumes W: "split_memory p W"
  shows "wdrop_local TYPE('l) N W \<le> SPECT (emb (\<lambda>r. r=()) (lift_acost ((N+1) *m Kscratch)))"
proof -
  obtain u v a b bk ws where w: "W=(u,v,a,b,bk,ws)" by (cases W)
  obtain bs where e: "bk=map Some bs" "length bs=N" using W unfolding w split_memory_def scratch_ok_def
    prod.case emptied_def by blast
  note q = spec_weaken[OF waqfree_spec costmult_mono_right[OF scratch_parts(2)]]
  show ?thesis unfolding w e wdrop_local_def prod.case mop_free_def nres_bind_left_identity
    by (rule spec_moreK, rule spec_bindK[OF q], rule scratch_release[OF e(2) bucket_fits(1)], simp)
qed

lemma batch_drop:
  assumes W: "batch_free p W"
  shows "wdrop_batch TYPE('l) N W \<le> SPECT (emb (\<lambda>r. r=()) (lift_acost ((N+1) *m Kscratch)))"
proof -
  obtain u a b aux bk where w: "W=(u,a,b,aux,bk)" by (cases W)
  obtain bs where e: "bk=map Some bs" "length bs=N" using W unfolding w prod.case emptied_def by blast
  note q = spec_weaken[OF waqfree_spec costmult_mono_right[OF scratch_parts(2)]]
  show ?thesis unfolding w e wdrop_batch_def prod.case mop_free_def nres_bind_left_identity
    by (simp only: split_beta, rule spec_moreK, rule spec_bindK[OF q], rule scratch_release[OF e(2) bucket_fits(1)], simp)
qed

end

end
