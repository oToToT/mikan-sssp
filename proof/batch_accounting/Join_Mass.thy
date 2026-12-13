section \<open>Mass of the requests to the recursive solver\<close>
theory Join_Mass
  imports "Mikan_Batch_Join.Join_Run_W"
begin

lemma deep_outer_rows:
  "length (node_outer (deep_band_node P tr t w bi bo)) \<le> 2*length (node_kids (deep_band_node P tr t w bi bo))"
proof -
  have h: "length (tagged_pieces w (deep_exact P tr)) = length (pieces w (deep_exact P tr))"
    using arg_cong[OF tagged_pieces_sets[of w "deep_exact P tr"], of length] by simp
  show ?thesis unfolding deep_band_node_def band_node.sel h
    using deep_outer_length[where w=w and A=P and plan=tr and Q=P] by simp
qed

context batch_word_call
begin

lemma join_parameters:
  "0 < A.G.vol X" "2 \<le> (2::nat)^A.e_pass" "16*(delta div 32) \<le> delta"
proof -
  show "0 < A.G.vol X" using A.G.vol_pos[OF dom(1,2)] by simp
  show "2 \<le> (2::nat)^A.e_pass"
    using power_increasing[OF batch_exponent_choice(1)[OF enabled(1)], of "2::nat"] by simp
  show "16*(delta div 32) \<le> delta" by presburger
qed

lemma join_mass:
  "kid_time (A.G.vol \<circ> fst) join_reqs \<le> 2 * A.G.vol X"
proof -
  note h = A.batch_kids_ok[OF dom(1,3) join_parameters]
  let ?L = "real bL" and ?M = "real (A.G.vol X)"
  let ?P = "\<lambda>(Y,e). Phi ?L (real (A.G.vol Y)) (real e)"
  have l: "0 < ?L" using A.G.L_pos by simp
  have d: "1 \<le> delta" using diam(1) by simp
  have paid: "sum_list (map ?P join_reqs) \<le> A.batch_phi X" using h by blast
  have density: "A.batch_density X \<le> 143/128"
    by (rule density_bounds(2)[OF l _ A.G.log_vol_le[OF dom(1,2)] _ A.G.log_d_le[OF d A.diam(2)]])
       (use join_parameters(1) d in simp_all)
  have upper: "A.batch_phi X \<le> ?M * (143/128)"
    using mult_left_mono[OF density, of ?M] by (simp add: Phi_def density_def mult.assoc)
  have child: "real ((A.G.vol \<circ> fst) z) \<le> ?P z" if mem: "z \<in> set join_reqs" for z
  proof -
    obtain Y e where z: "z=(Y,e)" by (cases z)
    have e: "1 \<le> e" using bspec[OF conjunct1[OF h] mem] by (simp add: z)
    show ?thesis unfolding z prod.case comp_apply fst_conv by (rule Phi_ge[OF l]) (use e in auto)
  qed
  have "real (kid_time (A.G.vol \<circ> fst) join_reqs) \<le> sum_list (map ?P join_reqs)"
    unfolding real_sum_list by (rule sum_list_mono, rule child, assumption)
  also have "\<dots> \<le> ?M * (143/128)" by (rule order_trans[OF paid upper])
  also have "\<dots> \<le> real (2 * A.G.vol X)" by simp
  finally show ?thesis by simp
qed

lemma pad_mass:
  "kid_time (A.G.vol \<circ> fst) join_reqs =
    kid_time (A.G.vol \<circ> fst) (node_kids inner_tr) + sum_list (map A.G.vol (A.batch_pads X A.e_pass))"
  using A.batch_request_sum[where f="\<lambda>K _. A.G.vol K", OF dom(1,3) join_parameters]
  by (simp only: comp_def case_prod_unfold)

lemma wide_mass:
  "kid_time (A.G.vol \<circ> fst) (node_kids wide_tr) =
    A.G.vol (A.rest_set X) + sum_list (map A.G.vol (A.batch_pads X A.e_pass))"
proof -
  note path = A.batch_output(1)[OF dom(1,3) join_parameters(1,2)]
  show ?thesis
    using wide_pad_sum[where select=read_cut and cs="A.batch_cuts X A.e_pass" and A=X and d=delta and f=A.G.vol]
    unfolding A.batch_wide_def deep_band_node_def band_node.sel case_prod_unfold cut_path_result(2)[OF path]
    by (simp only: comp_def)
qed


lemma inner_count:
  "length (node_kids inner_tr) \<le> 4*A.G.vol X+1"
  "length (node_outer inner_tr) \<le> 2*length (node_kids inner_tr)"
proof -
  let ?U = "A.rest_set X"
  note count = A.residual_child_count[where depth_bits="2^A.e_pass", OF dom(1,3) join_facts(2)]
  have len: "length (node_kids (A.residual_band_node X (2^A.e_pass) ?U)) \<le> 4*A.G.vol X+1"
    using count A.G.vol_mono[OF join_facts(2) dom(1)] unfolding vacant_def
    by (cases "A.rest_set X={}"; simp; arith)
  show "length (node_kids inner_tr) \<le> 4*A.G.vol X+1"
  proof (cases "A.batch_end X A.e_pass")
    case None then show ?thesis using len by (simp only: A.batch_inner_def option.case)
  next
    case (Some T)
    have "length (node_kids inner_tr) = 3"
      by (simp add: A.batch_inner_def Some A.seed_node_def A.seed_plan_def deep_band_node_def)
    then show ?thesis using join_parameters(1) by linarith
  qed
  show "length (node_outer inner_tr) \<le> 2*length (node_kids inner_tr)"
    by (cases "A.batch_end X A.e_pass")
      (simp_all only: A.batch_inner_def option.case A.seed_node_def A.residual_band_node_def deep_outer_rows)
qed

lemma wide_count:
  "length (node_kids wide_tr) \<le> 2*A.G.vol X+1"
  "length (node_outer wide_tr) \<le> 2*length (node_kids wide_tr)"
proof -
  let ?pads = "A.batch_pads X A.e_pass"
  note path = A.batch_output(1)[OF dom(1,3) join_parameters(1,2)]
  note pay = conjunct1[OF A.path_payments[OF dom(1) join_parameters(1) subset_refl path]]
  have each: "1 \<le> A.G.vol K" if k: "K \<in> set ?pads" for K
  proof -
    have sub: "K \<subseteq> V" and non: "K \<noteq> {}" using bspec[OF pay k] dom(1) by blast+
    show ?thesis using A.G.vol_pos[OF sub non] by simp
  qed
  have one: "sum_list (map (\<lambda>z. 1::nat) xs) = length xs" for xs :: "'a list" by (induction xs) auto
  have l: "length ?pads \<le> sum_list (map A.G.vol ?pads)"
    by (subst one[symmetric], rule sum_list_mono, rule each, assumption)
  have eq: "length (node_kids wide_tr) = 1 + length ?pads"
    using wide_pad_sum[where select=read_cut and cs="A.batch_cuts X A.e_pass" and A=X and d=delta and f="\<lambda>_. 1::nat"]
    unfolding A.batch_wide_def deep_band_node_def band_node.sel case_prod_unfold one .
  show "length (node_kids wide_tr) \<le> 2*A.G.vol X+1" using join_mass pad_mass eq l by linarith
  show "length (node_outer wide_tr) \<le> 2*length (node_kids wide_tr)"
    unfolding A.batch_wide_def by (rule deep_outer_rows)
qed

end
end
