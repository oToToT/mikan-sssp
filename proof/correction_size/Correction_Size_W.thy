section \<open>Computing all storage lengths from the compact graph\<close>
theory Correction_Size_W
  imports "Mikan_Region_Words.Region_Words" "Mikan_Level_Table.Level_Table_W"
begin
hide_const (open) Correctness.cost

type_synonym row_dims = "wscale_info \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat"
type_synonym correction_input = "nat list \<times> vrow \<times> vrow"
abbreviation "dims_assn TY \<equiv> scale_info_assn TY \<times>\<^sub>a scale_info_assn TY"
abbreviation "correction_input_assn TY \<equiv> wbcv TY \<times>\<^sub>a vrow_assn TY \<times>\<^sub>a vrow_assn TY"

definition wrow_sizes :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (row_dims \<times> nat list,ecost) nrest" where
  "wrow_sizes TY n m v = doN {
     ASSERT (n+3 < max_snat LENGTH('l) \<and> m+1 < max_snat LENGTH('l) \<and> n+m+1 < max_snat LENGTH('l));
     n1 \<leftarrow> SPECc2 ''add'' (+) n 1;
     n2 \<leftarrow> SPECc2 ''add'' (+) n1 1;
     n3 \<leftarrow> SPECc2 ''add'' (+) n2 1;
     m1 \<leftarrow> SPECc2 ''add'' (+) m 1;
     nm \<leftarrow> SPECc2 ''add'' (+) n m;
     cap \<leftarrow> SPECc2 ''add'' (+) nm 1;
     w \<leftarrow> wpub_bits TY n;
     z \<leftarrow> wpub_pow2 TY w;
     (b,L,size) \<leftarrow> wgrid_depth TY v;
     table \<leftarrow> wbit_lengths TY size;
     (cut,e,t,_) \<leftarrow> wgrid_setup TY table v b;
     RETURN (((n,z,w,L,b,e,t,cut),n1,n2,n3,m,m1,nm,cap,size),table) }"

sepref_register "wrow_sizes TYPE('l::len2)"
sepref_def wrow_sizes_impl is "uncurry2 (PR_CONST (wrow_sizes TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
        \<rightarrow>\<^sub>a dims_assn TYPE('l) \<times>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wrow_sizes_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

abbreviation "storage_units n m v \<equiv> n+m+Suc (max v (band_levels v)) + 1"
definition row_room where
  "row_room TY n m v \<longleftrightarrow> n+3 < max_snat (len_of TY) \<and> m+1 < max_snat (len_of TY) \<and>
      n+m+1 < max_snat (len_of TY) \<and> Suc (max v (band_levels v)) < max_snat (len_of TY) \<and>
      vq_sentinel n < max_snat (len_of TY) \<and> 8 < max_snat (len_of TY)"

definition scale_information :: "nat \<Rightarrow> nat \<Rightarrow> wscale_info" where
  "scale_information n v = (n,vq_sentinel n,bits n,band_levels v,band_bits v,
    nested_exponent (band_bits v),2^nested_exponent (band_bits v),fst (grid_config_of v (band_bits v)))"
abbreviation "input_sizes n m v \<equiv> (scale_information n v,n+1,n+2,n+3,m,m+1,n+m,n+m+1,
                   Suc (max v (band_levels v)))"

lemma add_size_costs:
  fixes n m v b l :: nat
  assumes "b\<le>n" "v\<le>l"
  shows "1+(1+(1+(1+(1+(1+(b+1+(1+(2*v+18+(l+1+(l+1)+(16+0)))))))))) \<le> 8*(n+m+l+1)+50"
  using assms unfolding distrib_left by linarith

lemma row_sizes:
  assumes room: "row_room TYPE('l::len2) n m v"
  shows "wrow_sizes TYPE('l) n m v \<le> level_cost (input_sizes n m v,btab_dp (Suc (max v (band_levels v))))
        (8*storage_units n m v + 50)"
proof -
  let ?sz = "Suc (max v (band_levels v))"
  have sizes: "n+3 < max_snat LENGTH('l) \<and> m+1 < max_snat LENGTH('l) \<and> n+m+1 < max_snat LENGTH('l)"
    "n < max_snat LENGTH('l)" "?sz < max_snat LENGTH('l)"
    "v < max_snat LENGTH('l)" "band_levels v < max_snat LENGTH('l)"
    "8 < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)" "vq_sentinel n < max_snat LENGTH('l)"
    using room max.cobounded1[of v "band_levels v"] max.cobounded2[of v "band_levels v"]
    unfolding row_room_def by linarith+
  note table = spec_weaken[OF bit_lengths[OF sizes(3,7)] costmult_mono_right[OF level_parts(1)]]
  note grid = spec_weaken[OF wgrid_setup_public[OF refl sizes(5,4)] costmult_mono_right[OF level_parts(2)]]
  show ?thesis unfolding wrow_sizes_def
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF sizes(1)])
     apply (rule spec_bindK[OF level_add], hypsubst)+
     apply (rule spec_bindK[OF level_bits[OF sizes(2,7)]], hypsubst)
     apply (rule spec_bindK[OF level_pow[OF sizes(8)]], hypsubst)
     apply (rule spec_bindK[OF grid_depth[OF sizes(3,6)]], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF table], hypsubst)
     apply (rule spec_bindK[OF grid], hypsubst)
     unfolding scale_information_def grid_config_of_def Let_def prod.case fst_conv
     apply (rule spec_retK[where n=0], simp add: add.assoc)
    by (rule add_size_costs[OF bits_le], rule le_SucI, rule max.cobounded1)
qed

locale packed_rows = word_rows +
  assumes rows_full: "\<And>out. length (to out) = length ef"
begin

abbreviation "arc_count \<equiv> length ef"
abbreviation "units \<equiv> storage_units N arc_count volume"
abbreviation "dims \<equiv> input_sizes N arc_count volume"
abbreviation "input_row out \<equiv> (st out,to out,eid out)"
abbreviation "source_rows \<equiv> (masses,input_row True,input_row False)"

lemma capacity: "row_capacity = arc_count" by (simp only: rows_full max.idem)

lemma rows_fit:
  assumes fit: "work_max c < max_snat LENGTH('l::len2)"
  shows "row_room TYPE('l) N arc_count volume"
proof -
  note H = solver_ceiling[OF fit]
  note U = work_base_bound[where c=c]
  have lim: "work_base c < max_snat LENGTH('l)" by (rule le_less_trans[OF calc_grows(3)[OF U(1)] H(2)])
  have sz: "Suc level_cap < max_snat LENGTH('l)" by (rule le_less_trans[OF U(2) lim])
  have z: "vq_sentinel N < max_snat LENGTH('l)" using two_power_bits[OF npos] U(3) lim by linarith
  show ?thesis unfolding row_room_def
    using sz z H(3) credit_bounds(1,2)[of c] capacity npos unfolding distrib_left by linarith
qed

lemma units_linear: "units \<le> 260 * (N+arc_count+volume+1)"
proof -
  have "bandL \<le> 256*Suc volume" by (rule order_trans[OF band_levels_le], rule mult_le_mono2, simp add: bits_le)
  then show ?thesis unfolding max_def by (auto split: if_splits; linarith)
qed

end

end
