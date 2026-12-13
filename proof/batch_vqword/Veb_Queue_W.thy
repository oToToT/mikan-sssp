section \<open>Distance buckets and the minimum queue on words\<close>
theory Veb_Queue_W
  imports "Mikan_Batch_Vops.Veb_Operations_W" "Mikan_Batch_Vqinit.Veb_Storage_W"
begin

text \<open>Only the first entry at a distance inserts a key into the set.
  Only the last extraction at that distance deletes it. Zero is the
  null pointer in a bucket. Record i has pointer i+1.\<close>

definition wvqlive :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> (bool,ecost) nrest" where
  "wvqlive TY z w q = (case q of (a,h,n,r) \<Rightarrow> doN {
     x \<leftarrow> wveb_first TY z 0 w a;
     SPECc2 ''icmp_slt'' (<) x z })"

sepref_register "wvqlive TYPE('l::len2)"
sepref_def wvqlive_impl is "uncurry2 (PR_CONST (wvqlive TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vq_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wvqlive_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition wvqpush :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> vqueue \<Rightarrow> (vqueue,ecost) nrest" where
  "wvqpush TY z w p q = (case p of (x,v) \<Rightarrow> case q of (a,h,n,r) \<Rightarrow> doN {
     i \<leftarrow> mop_array_nth h x;
     first \<leftarrow> SPECc2 ''icmp_eq'' (=) i 0;
     a \<leftarrow> MIf first (wvput TY (z,0,w,x,a)) (RETURN a);
     ASSERT (n+1 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''add'' (+) n 1;
     r \<leftarrow> mop_array_upd r n (v,i);
     h \<leftarrow> mop_array_upd h x j;
     RETURN (a,h,j,r) })"

sepref_register "wvqpush TYPE('l::len2)"
sepref_def wvqpush_impl is "uncurry3 (PR_CONST (wvqpush TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpair_assn TYPE('l))\<^sup>k *\<^sub>a
      (vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vq_assn TYPE('l)"
  unfolding PR_CONST_def wvqpush_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition wvqpop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> ((nat \<times> nat) \<times> vqueue,ecost) nrest" where
  "wvqpop TY z w q = (case q of (a,h,n,r) \<Rightarrow> doN {
     x \<leftarrow> wveb_first TY z 0 w a;
     i \<leftarrow> mop_array_nth h x;
     ASSERT (1 \<le> i);
     t \<leftarrow> SPECc2 ''sub'' (-) i 1;
     (v,j) \<leftarrow> mop_array_nth r t;
     last \<leftarrow> SPECc2 ''icmp_eq'' (=) j 0;
     a \<leftarrow> MIf last (wvdel TY (z,0,w,a)) (RETURN a);
     h \<leftarrow> mop_array_upd h x j;
     RETURN ((x,v),a,h,n,r) })"

sepref_register "wvqpop TYPE('l::len2)"
sepref_def wvqpop_impl is "uncurry2 (PR_CONST (wvqpop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpair_assn TYPE('l) \<times>\<^sub>a vq_assn TYPE('l)"
  unfolding PR_CONST_def wvqpop_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

end
