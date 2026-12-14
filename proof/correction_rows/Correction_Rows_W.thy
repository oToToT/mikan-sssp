section \<open>Constructing the graph views for the local, seeded and signed searches\<close>
theory Correction_Rows_W
  imports "Mikan_Correction_Size.Correction_Size_W" "Mikan_Pad_Rows.Pad_Rows_W"
begin
hide_const (open) Correctness.cost

text \<open>All copies are made once per scale. Recursive calls borrow the
  corresponding arrays or return them in the workspace.\<close>

definition wrows_main :: "'l::len2 itself \<Rightarrow> row_dims \<Rightarrow> correction_input \<Rightarrow> int list
    \<Rightarrow> (wmp_csr,ecost) nrest" where
  "wrows_main TY dims rows cst = (case dims of (_,n1,_,_,m,_) \<Rightarrow> case rows of (_, (s,t,i),_) \<Rightarrow> doN {
    s \<leftarrow> wclone_nat TY s n1;
    t \<leftarrow> wclone_nat TY t m;
    i \<leftarrow> wclone_nat TY i m;
    c \<leftarrow> wmcopy_labels TY cst m;
    RETURN (s,t,i,c) })"

definition wrows_local :: "'l::len2 itself \<Rightarrow> row_dims \<Rightarrow> correction_input \<Rightarrow> int list \<Rightarrow> nat list
    \<Rightarrow> (wlocal_input,ecost) nrest" where
  "wrows_local TY dims rows cst tb = (case dims of ((n,_),n1,_,_,m,_,_,_,nt) \<Rightarrow>
    case rows of (ms,(s,t,i),u,v,j) \<Rightarrow> doN {
    c \<leftarrow> wmcopy_labels TY cst m;
    a \<leftarrow> wclone_nat TY ms n;
    b \<leftarrow> wclone_nat TY tb nt;
    s \<leftarrow> wclone_nat TY s n1;
    t \<leftarrow> wclone_nat TY t m;
    i \<leftarrow> wclone_nat TY i m;
    u \<leftarrow> wclone_nat TY u n1;
    v \<leftarrow> wclone_nat TY v m;
    j \<leftarrow> wclone_nat TY j m;
    RETURN (c,a,b,(s,t,i),u,v,j) })"

definition wrows_batch :: "'l::len2 itself \<Rightarrow> row_dims \<Rightarrow> correction_input \<Rightarrow> int list \<Rightarrow> nat list
    \<Rightarrow> (wbatch_input,ecost) nrest" where
  "wrows_batch TY dims rows cst tb = (case dims of ((n,_),_,n2,_,m,m1,nm,_) \<Rightarrow>
    case rows of (ms,(_,_,i),_,_,j) \<Rightarrow> doN {
    a \<leftarrow> wpad_nat TY i m nm m;
    b \<leftarrow> wpad_nat TY j m nm m;
    c \<leftarrow> wpad_cost TY cst m m1;
    d \<leftarrow> wpad_nat TY ms n n2 0;
    e \<leftarrow> wclone_nat TY ms n;
    RETURN (a,b,c,d,tb,e) })"

definition wrows_seeds :: "'l::len2 itself \<Rightarrow> row_dims \<Rightarrow> correction_input \<Rightarrow> (wseed_rows,ecost) nrest" where
  "wrows_seeds TY dims rows = (case dims of ((n,_),n1,n2,n3,m,_,nm,_) \<Rightarrow>
    case rows of (ms,(s,t,_),u,v,_) \<Rightarrow> doN {
    a \<leftarrow> wtwo_more TY s n1 n3 m nm;
    b \<leftarrow> wpad_nat TY t m nm 0;
    c \<leftarrow> wtwo_more TY u n1 n3 m nm;
    d \<leftarrow> wpad_nat TY v m nm 0;
    e \<leftarrow> wtwo_more TY ms n n2 1 n1;
    RETURN (a,b,c,d,e) })"

definition wrows_dispose :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> wlocal_input \<Rightarrow> wbatch_input \<Rightarrow> (unit,ecost) nrest" where
  "wrows_dispose TY g loc bat = (case g of (s,t,i,c) \<Rightarrow> case loc of (d,a,b,(u,v,j),w,x,k) \<Rightarrow>
     case bat of (f,h,z,y,r,q) \<Rightarrow> doN {
       mop_free s; mop_free t; mop_free i; mop_free c;
       mop_free d; mop_free a; mop_free b; mop_free u; mop_free v; mop_free j;
       mop_free w; mop_free x; mop_free k;
       mop_free f; mop_free h; mop_free z; mop_free y; mop_free r; mop_free q })"

sepref_register "wrows_main TYPE('l::len2)" "wrows_local TYPE('l::len2)" "wrows_batch TYPE('l::len2)"
    "wrows_seeds TYPE('l::len2)" "wrows_dispose TYPE('l::len2)"

sepref_def wrows_main_impl is "uncurry2 (PR_CONST (wrows_main TYPE('l::len2)))"
  :: "(dims_assn TYPE('l))\<^sup>k *\<^sub>a (correction_input_assn TYPE('l))\<^sup>k
     *\<^sub>a (mlab_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wmp_csr_assn TYPE('l)"
  unfolding PR_CONST_def wrows_main_def by sepref_solver

sepref_def wrows_local_impl is "uncurry3 (PR_CONST (wrows_local TYPE('l::len2)))"
  :: "(dims_assn TYPE('l))\<^sup>k *\<^sub>a (correction_input_assn TYPE('l))\<^sup>k
     *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k \<rightarrow>\<^sub>a local_input_assn TYPE('l)"
  unfolding PR_CONST_def wrows_local_def by sepref_solver

sepref_def wrows_batch_impl is "uncurry3 (PR_CONST (wrows_batch TYPE('l::len2)))"
  :: "(dims_assn TYPE('l))\<^sup>k *\<^sub>a (correction_input_assn TYPE('l))\<^sup>k
     *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>d \<rightarrow>\<^sub>a batch_input_assn TYPE('l)"
  unfolding PR_CONST_def wrows_batch_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wrows_seeds_impl is "uncurry (PR_CONST (wrows_seeds TYPE('l::len2)))"
  :: "(dims_assn TYPE('l))\<^sup>k *\<^sub>a (correction_input_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wseed_rows_assn TYPE('l)"
  unfolding PR_CONST_def wrows_seeds_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wrows_dispose_impl is "uncurry2 (PR_CONST (wrows_dispose TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>d *\<^sub>a (local_input_assn TYPE('l))\<^sup>d *\<^sub>a (batch_input_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wrows_dispose_def by sepref_solver

lemma rows_dispose:
  "wrows_dispose TYPE('l::len2) g loc bat \<le> pad_cost () 0"
  unfolding wrows_dispose_def mop_free_def case_prod_beta nres_bind_left_identity
  by (rule spec_retK, rule refl)

context packed_rows
begin

abbreviation "short_input c \<equiv> (costs c,masses,level_cache,input_row True,input_row False)"
abbreviation "wide_input c \<equiv> (eid True @ replicate N arc_count,eid False @ replicate N arc_count,
                 costs c@[0],masses@[0,0],level_cache,masses)"
abbreviation "empty_seed_rows \<equiv> (st True@[arc_count,N+arc_count],to True@replicate N 0,
               st False@[arc_count,N+arc_count],to False@replicate N 0,masses@[1,N+1])"

lemma row_lengths:
  "length (st out)=N+1" "length (to out)=arc_count" "length (eid out)=arc_count"
  "length masses=N" "length (costs c)=arc_count" "length level_cache=Suc level_cap"
  by (simp add: csr rows_full, rule rows_full, simp add: csr rows_full,
      simp add: masses_def, simp add: costs_def, rule conjunct1[OF btab_dp])

context
  fixes TY :: "'l::len2 itself"
  assumes room: "row_room TYPE('l) N arc_count volume"
begin

lemma row_widths:
  "N < max_snat LENGTH('l)" "N+1 < max_snat LENGTH('l)" "N+2 < max_snat LENGTH('l)"
  "N+3 < max_snat LENGTH('l)" "arc_count < max_snat LENGTH('l)" "arc_count+1 < max_snat LENGTH('l)"
  "N + arc_count < max_snat LENGTH('l)" "Suc level_cap < max_snat LENGTH('l)"
  using room unfolding row_room_def by linarith+

lemmas copy_start = pad_copy_nat[OF row_lengths(1) row_widths(2)]
lemmas copy_heads = pad_copy_nat[OF row_lengths(2) row_widths(5)]
lemmas copy_ids = pad_copy_nat[OF row_lengths(3) row_widths(5)]
lemmas copy_mass = pad_copy_nat[OF row_lengths(4) row_widths(1)]
lemmas copy_costs = pad_copy_int[OF row_lengths(5) row_widths(5)]
lemmas copy_table = pad_copy_nat[OF row_lengths(6) row_widths(8)]

lemma main_rows_bound:
  "wrows_main TYPE('l) dims source_rows (costs c) \<le> pad_cost (solver_graph c) (2*N + 6*arc_count + 6)"
  unfolding wrows_main_def prod.case
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF copy_start], hypsubst)
   apply (rule spec_bindK[OF copy_heads], hypsubst)
   apply (rule spec_bindK[OF copy_ids], hypsubst)
   apply (rule spec_bindK[OF copy_costs], hypsubst)
   apply (rule spec_retK[where n=0], rule refl)
  unfolding distrib_left by linarith

lemma short_rows_bound:
  "wrows_local TYPE('l) dims source_rows (costs c) level_cache \<le>
    pad_cost (short_input c) (6*N + 10*arc_count + 2*Suc level_cap + 13)"
  unfolding wrows_local_def scale_information_def prod.case
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF copy_costs], hypsubst)
   apply (rule spec_bindK[OF copy_mass], hypsubst)
   apply (rule spec_bindK[OF copy_table], hypsubst)
   apply (rule spec_bindK[OF copy_start], hypsubst, rule spec_bindK[OF copy_heads], hypsubst,
             rule spec_bindK[OF copy_ids], hypsubst)+
   apply (rule spec_retK[where n=0], rule refl)
  unfolding distrib_left by linarith

lemma wide_rows_bound:
  "wrows_batch TYPE('l) dims source_rows (costs c) level_cache \<le>
    pad_cost (wide_input c) (8*N + 6*arc_count + 11)"
proof -
  have e: "arc_count+N=N+arc_count" by (rule add.commute)
  show ?thesis unfolding wrows_batch_def scale_information_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF pad_nat_bound[OF row_lengths(3) e row_widths(7)]], hypsubst)+
     apply (rule spec_bindK[OF pad_cost_bound[OF row_lengths(5) refl row_widths(6)]], hypsubst)
     apply (rule spec_bindK[OF pad_nat_bound[OF row_lengths(4) refl row_widths(3)]], hypsubst)
     apply (rule spec_bindK[OF copy_mass], hypsubst)
     apply (rule spec_retK[where n=0], simp only: numeral_2_eq_2 replicate_Suc replicate_0)
    unfolding distrib_left by linarith
qed

lemma seed_rows_bound:
  "wrows_seeds TYPE('l) dims source_rows \<le> pad_cost empty_seed_rows (10*N + 4*arc_count + 24)"
proof -
  have e: "arc_count+N=N+arc_count" by (rule add.commute)
  have u: "N+1+2=N+3" by simp
  note st = two_more_bound[OF row_lengths(1) u row_widths(4)]
  note to = pad_nat_bound[OF row_lengths(2) e row_widths(7)]
  show ?thesis unfolding wrows_seeds_def scale_information_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF st], hypsubst, rule spec_bindK[OF to], hypsubst)+
     apply (rule spec_bindK[OF two_more_bound[OF row_lengths(4) refl row_widths(3)]], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    unfolding distrib_left by linarith
qed
end
end

end
