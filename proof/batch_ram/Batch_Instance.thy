section \<open>Running the paired loop on a remainder of the original graph\<close>
theory Batch_Instance
  imports Batch_Loop
begin

text \<open>The two extra rows are outside the current region. The search
  accounts for their degrees, the reader assigns them zero weight,
  and all balls used by the division are subsets of the old region.\<close>

locale batch_instance =
  band_ram V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm
  for V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm +
  fixes X U :: "nat set" and extra :: "nat list" and j :: nat and ua :: "bool list"
  assumes region_X: "X \<subseteq> V" and rem: "U \<subseteq> X" and seeds: "set (take j extra) \<subseteq> U"
    and large: "6 \<le> b" and positive: "0 < G.vol X"
    and survive: "G.vol X < G.vol (set (take j extra)) * 2^(2^Suc (batch_exponent b))"
    and lengths: "length mass = N" "length extra = N" "j \<le> N" "length ua = Suc (Suc N)" "G.vol X < length btab"
    and spare: "\<And>v. v \<in> set extra \<Longrightarrow> v < N" and unique: "distinct (take j extra)"
    and active: "U = {v. v < Suc (Suc N) \<and> ua!v}"
begin

abbreviation "seed_ids \<equiv> set (take j extra)"
abbreviation "depth_exp \<equiv> batch_exponent b"
abbreviation "rounds_n \<equiv> capped_count L B.bG (Suc depth_exp)"
abbreviation "num_rows \<equiv> Suc (Suc N)"
abbreviation "aug_offsets out \<equiv> st out @ [length (to out)+j,length (to out)+N]"
abbreviation "aug_dest out \<equiv> to out @ extra"
abbreviation "aug_indices out \<equiv> eid out @ replicate N (length cst)"
abbreviation "aug_mass \<equiv> mass @ [Suc j,Suc N]"
abbreviation "read_weights \<equiv> mass @ [0,0]"

lemma subV: "U \<subseteq> V" by (rule subset_trans[OF rem region_X])
lemma ub: "v \<in> U \<Longrightarrow> v<N" using subV region by blast
lemma original_volume: "Y \<subseteq> U \<Longrightarrow> sum ((!) aug_mass) Y = G.vol Y"
  unfolding G.vol_def by (rule sum.cong[OF refl]) (use ub lengths(1) in \<open>auto simp: nth_append\<close>)

sublocale R: seed_rows N "st out" "to out" "eid out" cst mass extra j for out
  by (rule reserved_rows[OF lengths(1-3) spare])

lemma X_limit: "G.vol X \<le> Tm" by (rule order_trans[OF G.vol_mono[OF region_X subset_refl] Tm])

lemma grid_fits: "2^depth_exp * B.bG^2 \<le> L"
proof -
  note choice = batch_exponent_choice[OF large]
  interpret K: batch_parameters b depth_exp "2^b" L B.bG "2^depth_exp"
    by (rule batch_parameters.intro[OF large choice(1) refl L_band B.bG_def refl choice(2,3)])
  show ?thesis by (rule K.batch_grid_budget(1))
qed

lemma input_grid: "seed_grid U seed_ids ((!) aug_mass) (G.vol X) L B.bG rounds_n depth_exp"
  by (rule seed_grid.intro[OF G.finite_sub[OF subV] seeds positive B.params_pos(1) _ grid_fits order_refl])
    (unfold original_volume[OF seeds], rule survive)

lemma seed_debit:
  assumes "sum ((!) aug_mass) seed_ids \<le> h"
  shows "aug_mass!N + h + 1 \<le> 4*h"
proof -
  have a: "G.vol seed_ids \<le> h" using assms unfolding original_volume[OF seeds] .
  have pos: "0 < h" using a survive by (cases "G.vol seed_ids") auto
  show ?thesis by (rule R.seed_charge[OF unique _ pos]) (use a in \<open>simp add: G.vol_def\<close>)
qed

sublocale P: batch_pair E c U seed_ids D aug_mass "G.vol X" L B.bG rounds_n depth_exp r k w ltb num_rows
    "aug_offsets True" "aug_dest True" "aug_indices True" "aug_offsets False" "aug_dest False" "aug_indices False" "cst @ [0]" N ua read_weights btab
proof (rule batch_pair.intro[OF seed_pair.intro[OF input_grid input_grid] RK.nat_keys_axioms])
  have read_mass: "read_weights!v = aug_mass!v" if "v \<in> U" for v using ub[OF that] lengths by (simp add: nth_append)
  have src: "read_weights!N = 0" using lengths by (simp add: nth_append)
  have tab: "btab!x = bits x" if "x \<le> G.vol X" for x by (rule btab[OF order_trans[OF that X_limit]])
  show "batch_pair_axioms E c U seed_ids D aug_mass (G.vol X) w num_rows (aug_offsets True) (aug_dest True)
    (aug_indices True) (aug_offsets False) (aug_dest False) (aug_indices False) (cst @ [0]) N ua read_weights btab"
    by (rule batch_pair_axioms.intro[OF seeded_csr[OF subV seeds lengths(1-3) spare]
      seeded_csr[OF subV seeds lengths(1-3) spare] cap_w active src read_mass tab seed_debit])
qed

end

context batch_instance
begin

lemma direction_eq:
  "seeded_balls.direction E c U seed_ids out D (sum ((!) aug_mass)) =
   seeded_balls.direction E c U seed_ids out D G.vol"
proof -
  interpret H: seeded_balls E c U seed_ids out D .
  have sz: "sum ((!) aug_mass) \<circ> H.ball \<circ> f = G.vol \<circ> H.ball \<circ> f" for f :: "nat \<Rightarrow> nat"
    by (rule ext) (simp only: comp_def original_volume[OF H.ball_sub])
  show ?thesis by (intro ext) (simp only: H.direction_def Let_def sz)
qed

lemma search_eq: "P.full = batch_search X depth_exp seed_ids U"
  unfolding seed_search_def direction_eq by simp

lemma result:
  "case P.win of None \<Rightarrow> batch_search X depth_exp seed_ids U = None
    | Some out \<Rightarrow> (\<exists>z. batch_search X depth_exp seed_ids U = Some z \<and>
      seeded_balls.direction E c U seed_ids out D G.vol (G.vol X) L B.bG rounds_n = Some (z,P.charge))"
  using P.winner unfolding search_eq direction_eq .

lemma pay:
  assumes "batch_search X depth_exp seed_ids U = Some z"
  shows "P.charge \<le> 2 * G.vol (U - after_wide_cut U (Some z))"
  using P.end_mass_paid[OF assms[folded search_eq]] unfolding original_volume[OF Diff_subset] .

lemma budget_inputs: "P.start_mass = G.vol seed_ids" "P.pool_mass = G.vol U"
  by (rule original_volume[OF seeds], rule original_volume[OF subset_refl])

end

context batch_instance
begin

text \<open>The new rows have length N in each direction. A linear
  enlargement of the bound for the ordinary solver suffices for the
  new arrays, both searches and every timestamp in the loop.\<close>

lemma fit_arrays:
  "length ua = num_rows" "length aug_mass = num_rows" "length read_weights = num_rows" "G.vol X < length btab"
  using lengths by simp_all

lemma augmented_fits:
  assumes C: "bconst B" and t: "t \<le> B"
  shows "P.loop_fits t (2*B+2)"
proof -
  note grid = batch_reader_bounds[OF C large positive X_limit]
  have rem_mass: "P.pool_mass \<le> G.vol X" unfolding budget_inputs by (rule G.vol_mono[OF rem region_X])
  have n: "N \<le> B" and k: "Suc RK.K \<le> B" and w: "2^w \<le> B"
    and co: "2*D+mag cst \<le> B" and len: "\<forall>out. length (to out) \<le> B"
    using C unfolding bconst_def by blast+
  have m: "aug_mass!N = Suc j" by (rule R.source_mass(1))
  have z: "mag (cst @ [0]) = mag cst" by simp
  have dest_len: "length (aug_dest out) \<le> 2*B+2" for out
    using n spec[OF len, of out] by (simp only: length_append lengths(2); arith)
  have bound: "t+8*P.pool_mass+2 \<le> 2*B+2" using t grid(5) rem_mass by arith
  have src: "aug_mass!N + P.pool_mass \<le> 2*B+2"
  proof -
    have nj: "aug_mass!N \<le> Suc B" unfolding m using order_trans[OF lengths(3) n] by simp
    have u: "P.pool_mass \<le> B" by (rule order_trans[OF rem_mass bconst_T1[OF C X_limit]])
    show ?thesis by (rule order_trans[OF add_le_mono[OF nj u]]) simp
  qed
  have fine: "2*D+mag (cst @ [0]) \<le> 2*B+2" unfolding z using co by arith
  have ts: "t+8*P.pool_mass \<le> 2*B+2" "Suc (t+8*P.pool_mass) \<le> 2*B+2"
      "Suc (Suc (t+8*P.pool_mass)) \<le> 2*B+2" using bound by arith+
  have ctr: "2 * G.vol X + 1 \<le> 2*B+2" by (intro add_le_mono mult_le_mono2 bconst_T1[OF C X_limit]) simp
  have row_size: "num_rows \<le> 2*B+2" using n by arith
  have prod: "D * (4*B.bG*Suc rounds_n) \<le> B" by (rule order_trans[OF le_add1 grid(4)])
  have grow: "a \<le> B \<Longrightarrow> a \<le> 2*B+2" for a by arith
  show ?thesis unfolding P.loop_fits_def P.A.scan_fits_def P.B.scan_fits_def
      P.A.R.sconst_def P.B.R.sconst_def nat_int
    by (intro conjI dest_len src fine ts ctr row_size grow[OF k] grow[OF w] grow[OF prod]
      grow[OF grid(2)] grow[OF grid(3)] grow[OF wide_levels_bound[OF C]])
qed

end

context batch_instance
begin

abbreviation "search_outcome \<equiv> batch_search X depth_exp seed_ids U"
abbreviation "search_payment \<equiv> case search_outcome of None \<Rightarrow> G.vol U
    | Some z \<Rightarrow> 2 * G.vol (U - after_wide_cut U (Some z))"

lemma payment_limit: "P.charge \<le> search_payment"
proof (cases search_outcome)
  case None
  show ?thesis unfolding None option.case budget_inputs(2)[symmetric] by (rule P.mass_interval(3))
next
  case (Some z)
  show ?thesis unfolding Some option.case by (rule pay[OF Some])
qed

lemma loop_payment: "P.loop_bound \<le> P.loop_price * (8*search_payment) + 1"
  by (intro add_le_mono mult_le_mono2 payment_limit order_refl)

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_instance.result batch_instance.loop_payment
      batch_instance.augmented_fits})
  then () else error "Unexpected oracle in the instantiated decision loop"
\<close>
end
