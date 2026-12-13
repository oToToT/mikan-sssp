section \<open>Size of a local split before intersection\<close>
theory Split_Mass
  imports Clip_Set_W
begin

text \<open>The interval of a band lies entirely inside its selected
  block. The mass charged to it is at most the growth of the block,
  hence at most the mass of its core. In particular this part of the
  time bound is independent of the number of shells in the block.\<close>

context band_csr
begin

lemma band_within_core:
  assumes Q: "Q \<subseteq> V" and s: "s \<in> Q"
    and cut: "cap_trial T (points out Q s) = Some (A,B,Z)"
  shows "G.vol Z \<le> G.vol A"
proof -
  interpret S: settled_balls E c Q s out D mass "points out Q s" by (rule divider.traces[OF Q s])
  let ?ps = "points out Q s"
  let ?f = "\<lambda>i. prefix_weight mass ?ps (cap_rad i)"
  obtain i where pick: "cap_index T ?ps = Some i"
    using cut unfolding cap_trial_def by (cases "cap_index T ?ps") auto
  then obtain k where ch: "local_pick L T Gr.G0 ?f Gr.N0 = Some (Light_Cut k i)"
    unfolding cap_index_def by (auto split: option.splits band_choice.splits)
  have A: "A = prefix_ball ?ps (cap_rad i)" and Z: "Z = prefix_band ?ps (cap_rad i) cap_peel"
    using cut unfolding cap_trial_def pick by simp_all
  note k = local_pick_light[OF ch]
  have end_le: "4*Gr.G0*Suc k \<le> cap_shells" by (rule mult_le_mono2) (use k(2) in simp)
  have ib: "i+Gr.G0 \<le> cap_shells" "Gr.G0 \<le> i" using k(3,4) end_le by simp_all
  have lo: "cap_rad (i-Gr.G0)+cap_peel \<le> cap_rad i"
    using grid_step[of D cap_shells "i-Gr.G0" Gr.G0] ib(2) by simp
  have hi: "cap_rad i + cap_peel \<le> cap_rad (i+Gr.G0)" by (rule grid_step)
  have top: "cap_rad (i+Gr.G0) \<le> 2*D" using cap_rad_le[OF ib(1)] by simp
  have eq: "S.vol X = G.vol X" for X by (simp add: G.vol_def)
  have sv: "?f j = G.vol (S.ball (cap_rad j))" if "j \<le> cap_shells" for j
    using S.prefix_facts(2)[of "cap_rad j"] cap_rad_le[OF that] by (simp add: eq)
  have va: "G.vol A = ?f i" using sv[of i] S.prefix_facts(1)[of "cap_rad i"] cap_rad_le[of i] ib by (simp add: A)
  have ib': "i-Gr.G0 \<le> cap_shells" using ib by arith
  have band: "G.vol Z \<le> ?f (i+Gr.G0)-?f (i-Gr.G0)"
    using S.prefix_band_vol[OF lo hi top] sv[OF ib(1)] sv[OF ib'] by (simp add: Z eq)
  have mono: "?f x \<le> ?f y" if "x \<le> y" for x y
    by (rule prefix_weight_mono[OF grid_mono[where D=D and k=cap_shells, OF that]])
  have hi': "?f (i+Gr.G0) \<le> ?f (4*Gr.G0*Suc k)"
    by (rule mono) (use k(4) in \<open>simp; arith\<close>)
  have lo': "?f (4*Gr.G0*k) \<le> ?f (i-Gr.G0)" by (rule mono) (use k(3) in arith)
  have core: "?f (4*Gr.G0*k) \<le> ?f i" by (rule mono) (use k(3) in arith)
  show ?thesis unfolding va using band k(1) lo' hi' core by arith
qed

abbreviation "local_kids P \<equiv> node_kids (single_node P)"
abbreviation "local_outer_sets P \<equiv> map snd (node_outer (single_node P))"
abbreviation "local_pieces P A \<equiv> map (\<lambda>Z. Z \<inter> A) (local_outer_sets P)"

lemma local_containment:
  assumes "Z \<in> set (local_outer_sets P)"
  shows "Z \<subseteq> P"
proof -
  let ?tr = "deep_exact P (cap_plan P)"
  obtain i where i: "i < length (pieces cap_peel ?tr)" "Z=pieces cap_peel ?tr ! i"
    using assms unfolding single_node_def deep_band_node_def band_node.sel tagged_pieces_sets in_set_conv_nth by blast
  show ?thesis unfolding i(2) using pieces_sub[OF i(1)] by simp
qed

lemma cap_record_counts:
  assumes P: "P \<subseteq> V" and side: "cap_collection P = Some (Band_Side sd xs R)"
  shows "length xs \<le> G.vol P"
    "sum_list (map (G.vol \<circ> snd) (side_outs sd xs R)) \<le> 2*G.vol P"
proof -
  let ?ok = "\<lambda>x. 0 < G.vol (fst x) \<and> G.vol (snd (snd x)) \<le> G.vol (fst x)"
  have led: "R\<subseteq>P \<and> G.vol P=G.vol R+sum_list (map (G.vol \<circ> fst) xs) \<and> (\<forall>x\<in>set xs. ?ok x)"
  proof -
    have "R \<subseteq> (if sd then P else P) \<and>
      G.vol (if sd then P else P) = G.vol R+sum_list (map (G.vol \<circ> fst) xs) \<and> (\<forall>x\<in>set xs. ?ok x)"
    proof (rule B.collect_mass[OF side subset_refl subset_refl P])
      fix U W s out A B Z
      assume sub: "U\<subseteq>P" "W\<subseteq>P" and elt: "s\<in>U\<inter>W" and cut: "cap_budget_trial P U W s = Band_Cut out A B Z"
      let ?Q = "if out then U else W"
      have subq: "?Q \<subseteq> P" and sq: "s\<in>?Q" using sub elt by auto
      note full = cap_measured(3)[OF P sub elt cut]
      note paid = band_within_core[OF subset_trans[OF subq P] sq cap_full_trial(1)[OF P subq sq full]]
      have core: "s\<in>A" "A\<subseteq>?Q" using cap_ok_cases(2)[OF cap_budget_ok[OF P] sub elt cut] by blast+
      have pos: "1\<le>G.vol A" by (rule G.vol_pos) (use core subq P in blast)+
      show "A\<subseteq>?Q \<and> ?ok (A,B,Z)" using core(2) paid pos by (simp; arith)
    qed
    then show ?thesis by simp
  qed
  have eq: "G.vol P=G.vol R + sum_list (map (G.vol \<circ> fst) xs)" using led by blast
  have n: "length ys \<le> sum_list (map (G.vol \<circ> fst) ys) \<and>
     sum_list (map (\<lambda>x. G.vol (fst x) + G.vol (snd (snd x))) ys) \<le> 2*sum_list (map (G.vol \<circ> fst) ys)"
    if "\<forall>x\<in>set ys. ?ok x" for ys
    using that
  proof (induction ys)
    case Nil show ?case by simp
  next
    case (Cons x ys)
    have ok: "?ok x" "\<forall>x\<in>set ys. ?ok x" using Cons.prems by simp_all
    note ih = Cons.IH[OF ok(2)]
    show ?case using ih ok(1) by (simp only: list.map length_Cons sum_list.Cons comp_apply distrib_left; arith)
  qed
  show "length xs \<le> G.vol P" "sum_list (map (G.vol \<circ> snd) (side_outs sd xs R)) \<le> 2*G.vol P"
    using n[OF conjunct2[OF conjunct2[OF led]]] eq unfolding side_outs_sum by arith+
qed

lemma local_row_limit:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
  shows "sum_list (map G.vol (local_outer_sets P)) \<le> 5*G.vol P \<and>
    length (local_outer_sets P) \<le> 2*G.vol P+5 \<and>
    length (local_outer_sets P)+1 = 2 * length (local_kids P)"
proof (cases rule: cap_cases[OF P inv, case_names center side])
  case (center s)
  have count: "length (local_outer_sets P) = 5" "length (local_kids P) = 3"
    by (simp_all add: single_node_def cap_center_plan(1)[OF center(1)] Inner.thin_plan_def deep_band_node_def)
  have copies: "sum_list (map (\<lambda>_. G.vol P) ys) = length ys * G.vol P" for ys :: "nat set list"
    by (induction ys) simp_all
  have "sum_list (map G.vol (local_outer_sets P)) \<le>
       sum_list (map (\<lambda>_. G.vol P) (local_outer_sets P))"
    by (rule sum_list_mono, rule G.vol_mono[OF local_containment P])
  then show ?thesis unfolding copies count by simp
next
  case (side sd xs R)
  note size = cap_record_counts[OF P side(1)]
  show ?thesis
    unfolding single_node_side[OF P side(1)] band_node.sel map_map length_map side_count side_kids_length
    apply (intro conjI)
    using size by (linarith, linarith, simp)
qed

end
end
