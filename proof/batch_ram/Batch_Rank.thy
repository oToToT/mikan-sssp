section \<open>The budget at which a direction is decided\<close>
theory Batch_Rank
  imports Batch_Layers
begin

text \<open>The complete search is used only for the specification. Its
  chosen block has an end mass q. A search with budget b reports the
  same choice, including q, exactly when b is at least q.\<close>

locale seed_grid =
  A: seeded_balls E c U seeds out D
  for E c U seeds out D +
  fixes m :: "nat \<Rightarrow> nat" and M L G n e :: nat
  assumes fin: "finite U" and sub: "seeds \<subseteq> U" and M: "0 < M" and G: "0 < G"
    and lo: "M < sum m seeds * 2^(2^Suc e)"
    and budget: "2^e * G^2 \<le> L" and room: "capped_count L G (Suc e) \<le> n"
begin

abbreviation "radius i \<equiv> grid D (4*G*n) i"
abbreviation "sizes \<equiv> sum m \<circ> A.ball \<circ> grid D (4*G*n)"
abbreviation "pick \<equiv> capped_pick L M G sizes (\<lambda>z. M < 4*z) n"
abbreviation "choice \<equiv> the pick"
abbreviation "rank_index \<equiv> block_end G choice"
abbreviation "end_mass \<equiv> sizes rank_index"
abbreviation "answer \<equiv> (choice,end_mass)"

lemma seed_low: "sum m seeds \<le> sizes i"
  unfolding comp_def
  by (rule sum_mono2[OF finite_subset[OF A.ball_sub fin] A.seed_in[OF sub]]) simp

lemma start: "M < sizes 0 * 2^(2^Suc e)" by (rule less_le_trans[OF lo mult_le_mono1[OF seed_low]])

lemma picked: "pick = Some choice"
proof -
  have mono: "sizes i \<le> sizes (Suc i)" for i
    unfolding comp_def by (rule sum_mono2[OF finite_subset[OF A.ball_sub fin] A.ball_mono[OF grid_mono]]) simp_all
  have p: "0 < sizes 0" using seed_low[of 0] lo by (cases "sum m seeds") auto
  have L: "0 < L" using budget G by (cases "L=0") auto
  have h: "M < 4*z" if "M \<le> 2*z" for z using that M by arith
  obtain z where "pick = Some z" using capped_pick_total[where s=sizes and heavy="\<lambda>z. M < 4*z",
    OF L G p mono less_imp_le[OF start] room h] by blast
  then show ?thesis by simp
qed

lemma mass_bounds: "sum m seeds \<le> end_mass" "end_mass \<le> sum m U"
proof -
  show "sum m seeds \<le> end_mass" by (rule seed_low)
  show "end_mass \<le> sum m U" unfolding comp_def by (rule sum_mono2[OF fin A.ball_sub]) simp
qed

lemma decision:
  "A.direction (sum m) M L G n = (case choice of Heavy_Block k \<Rightarrow> None
    | Light_Cut k i \<Rightarrow> Some (A.as_cut (radius i) (radius (Suc i)), end_mass))"
proof -
  obtain z where z: "pick = Some z" using picked by blast
  show ?thesis by (cases z) (simp_all only: A.direction_def Let_def z option.case option.sel band_choice.case block_end_def block_of_def)
qed

end

context batch_source
begin

lemma ranked_trace:
  fixes s :: "nat \<Rightarrow> nat" and z :: band_choice and q :: nat
  assumes g: "seed_grid U seeds ((!) mass) M L G n e"
    and post: "Q.ball_post (mass!root + b) ps stop_at"
    and stop: "\<forall>K. stop_at = Some K \<longrightarrow> mass!root + b < Q.layer_volume K"
    and read: "reader_mass!root = 0" "\<And>v. v \<in> U \<Longrightarrow> reader_mass!v = mass!v"
    and table: "\<And>x. x \<le> M \<Longrightarrow> bt!x = bits x"
  defines "s \<equiv> sum ((!) mass) \<circ> A.ball \<circ> grid D (4*G*n)"
    and "z \<equiv> the (capped_pick L M G s (\<lambda>z. M < 4*z) n)"
    and "q \<equiv> s (block_end G z)"
  shows "tval (rreader.tbatch_rank reader_mass ps bt L M G n D (4*G*n) (2*M+1) stop_at)
       = (if q \<le> b then Some (z,q) else None)"
proof -
  interpret F: seed_grid E c U seeds out D "(!) mass" M L G n e by (rule g)
  interpret R: rreader reader_mass ps bt L M G n D "4*G*n" "D div (4*n)" by unfold_locales (rule table)
  have r: "R.rad i \<le> 2*D" if "i \<le> 4*G*n" for i using grid_cap[OF that, of D] unfolding grid_def by arith
  have agree: "R.wt i = F.sizes i" if "i \<le> 4*G*n" "\<not> inc_le stop_at (int (R.rad i))" for i
    using read_complete(2)[OF post r[OF that(1)] that(2) read] by (simp only: comp_def grid_def)
  note ranked = R.tbatch_rank_prefix[where s=F.sizes, OF F.budget F.G F.start agree F.picked]
  note fits = complete_iff_budget[OF post stop r[OF batch_end_le[OF F.picked]]]
  have done_iff: "\<not> inc_le stop_at (int (R.rad F.rank_index)) \<longleftrightarrow> F.end_mass \<le> b"
    using fits by (simp only: comp_def grid_def)
  have flip: "(if a then None else Some u) = (if f then Some u else None)"
    if "\<not>a \<longleftrightarrow> f" for a f u using that by auto
  show ?thesis unfolding q_def z_def s_def
    by (rule trans[OF ranked flip[OF done_iff]])
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_source.ranked_trace seed_grid.mass_bounds seed_grid.decision})
  then () else error "Unexpected oracle in the seeded direction"
\<close>

end
