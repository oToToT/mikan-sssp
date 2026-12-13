section \<open>Ball search with arbitrary ties and agreement below the cutoff\<close>
theory Read_RAM
  imports Tick "Mikan_Band.Band_Budget" "Mikan_Math.Ball_Budget"
begin

definition hrec :: "nat \<times> nat \<Rightarrow> helem" where "hrec p = (int (fst p), snd p)"

lemma hrec_simp [simp]: "hrec (a, v) = (int a, v)" by (simp add: hrec_def)

context bsearch
begin

lemma binv_mset:
  assumes "binv b (lab, seen, h, pts, bud, inc)" "heap_ok h'" "mset h' = mset h"
  shows "binv b (lab, seen, h', pts, bud, inc)"
proof -
  have same: "set h' = set h" using assms(3) by (rule mset_eq_setD)
  show ?thesis using assms(1) by (simp add: binv_def core_inv_def bsettled_def same assms(2,3))
qed

lemma root_choice:
  assumes ok: "heap_ok h" and m: "mset h = image_mset hrec M" and p: "p \<in># M"
    and least: "\<forall>q\<in>#M. fst p \<le> fst q"
  obtains h' where "heap_ok h'" "mset h' = mset h" "h' \<noteq> []" "h' ! 0 = hrec p"
proof -
  have sh: "set h = hrec ` set_mset M" using arg_cong[OF m, of set_mset] by simp
  have "hrec p \<in> set h" unfolding sh using p by (rule imageI)
  then obtain i where i: "i < length h" "h ! i = hrec p" by (auto simp: in_set_conv_nth)
  have low: "fst (h ! i) \<le> fst (h ! j)" if j: "j < length h" for j
  proof -
    have "h ! j \<in> hrec ` set_mset M" using nth_mem[OF j] unfolding sh .
    then obtain q where q: "q \<in># M" "h ! j = hrec q" by blast
    show ?thesis using least q i(2) by (simp add: hrec_def)
  qed
  note C = choose_heap_min[OF ok i(1) low]
  have ne: "Heap_Model.swap h 0 i \<noteq> []"
  proof
    assume "Heap_Model.swap h 0 i = []"
    then have "length h = 0" by (metis Heap_Model.length_swap list.size(3))
    then show False using i(1) by simp
  qed
  show ?thesis by (rule that[OF C(1) C(2) ne C(3)[unfolded i(2)]])
qed

lemma blen_mag:
  assumes "e < length to" shows "blen e \<le> int (mag cst)"
proof -
  have "eid ! e < length cst" using heads[OF assms] by simp
  then have "mag (cst ! (eid ! e)) \<le> mag cst" by (intro mag_list_elem nth_mem)
  then show ?thesis unfolding blen_def by auto
qed

lemma ball_post_volume:
  assumes p: "ball_post b ps inc" and S: "S \<subseteq> snd ` set ps"
  shows "sum ((!) mass) S \<le> b"
proof -
  have dis: "distinct (map snd ps)" and tot: "sum_list (map (\<lambda>(k, x). mass ! x) ps) \<le> b"
    using p unfolding ball_post_def by blast+
  have "sum ((!) mass) S \<le> sum ((!) mass) (set (map snd ps))" by (rule sum_mono2) (use S in auto)
  also have "\<dots> = sum_list (map ((!) mass) (map snd ps))" by (rule sum_list_distinct_conv_sum_set[symmetric, OF dis])
  also have "\<dots> = sum_list (map (\<lambda>(k, x). mass ! x) ps)" by (simp add: comp_def case_prod_unfold)
  finally show ?thesis using tot by linarith
qed

lemma stop_below:
  assumes p1: "ball_post b ps1 (Some K1)" and l1: "b < layer_volume K1"
    and p2: "ball_post b ps2 inc2" and R: "0 \<le> R" "K1 \<le> R" and n2: "\<not> inc_le inc2 R"
  shows False
proof -
  let ?S = "{v. v < N \<and> \<delta> v \<le> enat (nat K1)}"
  have K1cap: "K1 \<le> cap" using p1 unfolding ball_post_def by blast
  have nk: "int (nat K1) = max 0 K1" by simp
  have sub: "?S \<subseteq> snd ` set ps2"
  proof
    fix x assume "x \<in> ?S"
    then have x: "x < N" "\<delta> x \<le> enat (nat K1)" by auto
    then obtain d where d: "\<delta> x = enat d" "d \<le> nat K1" by (cases "\<delta> x") auto
    have di: "int d \<le> max 0 K1" using d(2) nk by linarith
    have dc: "int d \<le> cap" using di K1cap cap by linarith
    have dK: "\<forall>K. inc2 = Some K \<longrightarrow> int d < K" using n2 di R by (auto simp: inc_le_def)
    show "x \<in> snd ` set ps2" using p2 x(1) d(1) dc dK unfolding ball_post_def by blast
  qed
  have "layer_volume K1 = sum ((!) mass) ?S" by (simp add: layer_volume_def)
  then show False using ball_post_volume[OF p2 sub] l1 by simp
qed

lemma inc_agree:
  assumes p1: "ball_post b ps1 inc1" "\<forall>z. inc1 = Some z \<longrightarrow> b < layer_volume z"
    and p2: "ball_post b ps2 inc2" "\<forall>z. inc2 = Some z \<longrightarrow> b < layer_volume z" and R: "0 \<le> R"
  shows "inc_le inc1 R \<longleftrightarrow> inc_le inc2 R"
proof
  assume "inc_le inc1 R"
  then obtain K where K: "inc1 = Some K" "K \<le> R" by (auto simp: inc_le_def)
  show "inc_le inc2 R"
  proof (rule ccontr)
    assume "\<not> inc_le inc2 R"
    then show False using stop_below[of b ps1 K ps2 inc2 R] p1 p2(1) R K by simp
  qed
next
  assume "inc_le inc2 R"
  then obtain K where K: "inc2 = Some K" "K \<le> R" by (auto simp: inc_le_def)
  show "inc_le inc1 R"
  proof (rule ccontr)
    assume "\<not> inc_le inc1 R"
    then show False using stop_below[of b ps2 K ps1 inc1 R] p2 p1(1) R K by simp
  qed
qed

end

context queue_view
begin

lemma cutoff_layer: "\<forall>z. cutoff b = Some z \<longrightarrow> b < Q.layer_volume z"
proof (intro allI impI)
  fix z assume c: "cutoff b = Some z"
  have I: "Q.binv b (start b)" by (rule Q.binit) simp_all
  obtain lab seen h ps bud where zs: "settled b = (lab, seen, h, ps, bud, Some z)"
    using c by (cases "settled b") auto
  show "b < Q.layer_volume z" by (rule Q.queue_stopped_layer[OF I]) (simp only: budget_post(1) zs)
qed

end

context band_csr
begin

text \<open>Two search results agree below their cuts: they see the same cut from every nonnegative
  radius, and below it the same balls and weights.\<close>

definition same_below :: "helem list \<Rightarrow> int option \<Rightarrow> helem list \<Rightarrow> int option \<Rightarrow> bool" where
  "same_below ps1 inc1 ps2 inc2 \<longleftrightarrow> (\<forall>R\<ge>0. inc_le inc1 R \<longleftrightarrow> inc_le inc2 R) \<and>
     (\<forall>r. r \<le> 2*D \<longrightarrow> \<not> inc_le inc1 (int r) \<longrightarrow>
        prefix_ball ps1 r = prefix_ball ps2 r \<and> prefix_weight mass ps1 r = prefix_weight mass ps2 r)"

lemma same_below_sym:
  assumes "same_below ps1 inc1 ps2 inc2" shows "same_below ps2 inc2 ps1 inc1"
proof -
  have i: "\<forall>R\<ge>0. inc_le inc1 R \<longleftrightarrow> inc_le inc2 R" using assms by (simp add: same_below_def)
  have "\<not> inc_le inc1 (int r)" if "\<not> inc_le inc2 (int r)" for r using i that by simp
  then show ?thesis using assms unfolding same_below_def by metis
qed

end

end
