section \<open>A single polynomial word bound for all input arrays and price updates\<close>
theory Public_Input
  imports Front_RAM "Mikan_Scaling.Scaling_Rows"
begin
hide_const (open) Correctness.cost

text \<open>The envelope of the public search. The first term holds the labels of the
  pre-check, which examines at most 4m arcs, so a label is the weight of a walk of at
  most 4m arcs. The second covers a scaling run, the third the arrays.\<close>

definition public_max :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "public_max n m Y = 4 * ((m+1) * (Y+1)) + scale_max n m (n + 2 * m) (Suc Y) + 8*(n+m+Y+8)"

lemma weight_mag: "z \<in> set (weights A) \<Longrightarrow> mag z \<le> mag A"
proof -
  assume "z \<in> set (weights A)"
  then obtain x where "x \<in> set A" "z=snd (snd x)" by auto
  then show ?thesis using mag_list_elem[of x A] by (simp add: mag_prod_def)
qed

lemma input_weight_mag: "weight_bound A \<le> Suc (mag A)"
  unfolding weight_bound_def
proof (rule Max.boundedI)
  fix x assume "x \<in> insert 1 (set (map (\<lambda>z. nat (- z)) (weights A)))"
  then consider "x=1" | z where "z \<in> set (weights A)" "x=nat (-z)" by auto
  then show "x \<le> Suc (mag A)"
  proof cases
    case 1 then show ?thesis by simp
  next
    case 2 then show ?thesis using weight_mag[OF 2(1)] by (simp; linarith)
  qed
qed simp_all

lemma scale_max_mono:
  assumes a: "p \<le> n" "q \<le> m" "v \<le> w"
  shows "scale_max p q v Y \<le> scale_max n m w Y"
proof -
  have c: "(calc_limit (scale_base p q v) (band_levels v) + 8)^3 \<le>
      (calc_limit (scale_base n m w) (band_levels w) + 8)^3"
    by (rule power_mono, rule add_right_mono, rule calc_limit_mono[OF scale_base_mono[OF a]
        band_levels_mono[OF a(3)]]) simp
  have s: "2^78 * Suc v ^ 3 \<le> (2::nat)^78 * Suc w ^ 3"
    by (rule mult_le_mono2, rule power_mono) (use a in simp_all)
  have p: "8 * (p+8) * (price_bound p Y + 4) \<le> 8 * (n+8) * (price_bound n Y + 4)"
    unfolding price_bound_def by (intro mult_le_mono add_right_mono order_refl) (use a in simp_all)
  have k: "2*((4*p+4)+5*p+4) + q \<le> 2*((4*n+4)+5*n+4) + m" using a by simp
  have r: "2 * (2*((4*p+4)+5*p+4) + q + 2^78 * Suc v ^ 3 + 1) + 1 \<le>
      2 * (2*((4*n+4)+5*n+4) + m + 2^78 * Suc w ^ 3 + 1) + 1"
    by (intro add_mono mult_le_mono2 order_refl k s)
  have e: "2 * (q+2) \<le> 2 * (m+2)" using a by simp
  show ?thesis unfolding scale_max_def by (intro add_mono c r p e)
qed

context unbounded_compaction
begin

lemma full_rows:
  "length (rid out) = length C" "length (rto out) = length C"
  "\<And>i. i \<in> set (rid out) \<Longrightarrow> i < length C"
proof -
  let ?key = "if out then tails C else targets C"
  have ends: "\<And>i. i < length ?key \<Longrightarrow> ?key ! i < rN" using compact_ends by (cases out) auto
  note I = edge_ids[OF ends]
  have k: "length ?key = length C" by simp
  show "length (rid out) = length C" "length (rto out) = length C"
    "\<And>i. i \<in> set (rid out) \<Longrightarrow> i < length C"
    using I[unfolded k] unfolding row_ids_def row_heads_def by auto
qed

sublocale P: scale_rows rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
proof -
  interpret S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
    by (rule compact_rows(1))
  show "scale_rows rN rst rto rid (tails C) (targets C) rW rraw edgeweight"
    by (rule scale_rows.intro[OF _ S.staged_sssp_axioms], rule packed_rows.intro[OF S.word_rows_axioms], rule packed_rows_axioms.intro) (simp add: full_rows)
qed

lemma original_weights: "P.costs edgeweight = weights C"
proof (rule nth_equalityI)
  show "length (P.costs edgeweight) = length (weights C)" by (simp add: P.costs_def)
  fix i assume i: "i < length (P.costs edgeweight)"
  then have j: "i < length C" by (simp add: P.costs_def)
  obtain u v z where q: "C!i = (u,v,z)" by (cases "C!i")
  have "(u,v,z) \<in> set P.H.input" using nth_mem[OF j] unfolding compact_rows(2) q .
  then have "z = edgeweight u v" using P.H.G.arcs[of u v z] by simp
  then show "P.costs edgeweight ! i = weights C ! i" by (simp add: P.costs_def j q)
qed

lemma compact_mag:
  "mag (weights C) \<le> mag A" "mag rraw \<le> mag A"
proof -
  show w: "mag (weights C) \<le> mag A"
  proof (rule mag_map_le)
    fix x assume mem: "x \<in> set C"
    obtain u v z where X: "x = (u,v,z)" by (cases x)
    have e: "z \<in> set (weights A)" using D.lift_edge[OF mem[unfolded X]] by force
    show "mag ((snd \<circ> snd) x) \<le> mag A" unfolding X comp_apply snd_conv by (rule weight_mag[OF e])
  qed
  show "mag rraw \<le> mag A" by (rule mag_map_le, rule mag_nth_le[OF w]) (simp add: full_rows(3))
qed

lemma public_machine:
  assumes fit: "public_max n (length A) (mag A) < max_snat LENGTH('l::len2)"
  shows "scale_machine TYPE('l) rN rst rto rid (tails C) (targets C) rW rraw edgeweight rT
      (Suc (mag A))"
proof (rule scale_machine.intro[OF P.scale_rows_axioms], rule scale_machine_axioms.intro)
  show "rW \<le> Suc (mag A)" by (rule order_trans[OF wb_le input_weight_mag])
  show "mag rraw \<le> Suc (mag A)" "mag (P.costs edgeweight) \<le> Suc (mag A)"
    unfolding original_weights using compact_mag by simp_all
  show "mag (rT u) \<le> 4*rN" for u
    by (rule order_trans[OF row_certificate_mag P.nrounds(1)])
  have m: "length C \<le> length A" using compact_arc_count by simp
  have v: "P.volume \<le> n + 2 * length A" using vol_le[unfolded rvol] compact_vertex_count m by simp
  have le: "scale_max rN (length C) P.volume (Suc (mag A)) \<le>
      scale_max n (length A) (n+2*length A) (Suc (mag A))"
    by (rule scale_max_mono[OF compact_vertex_count m v])
  show "scale_max rN P.arc_count P.volume (Suc (mag A)) < max_snat LENGTH('l)"
    using fit le unfolding length_map public_max_def by arith
qed

lemma core_as_rows:
  "grid_core_answer C rN edgeweight = P.grid_answer"
  unfolding grid_core_answer_def solve_from_rows_def by (simp only: Let_def case_prod_unfold)

end

end
