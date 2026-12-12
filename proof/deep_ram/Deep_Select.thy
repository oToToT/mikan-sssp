section \<open>Testing a stored center before reading the wide grid\<close>
theory Deep_Select
  imports Deep_Wide_Bridge
begin

context rreader
begin

text \<open>The restart limit is available from setup. Dividing first
  keeps the comparison within the volume of the region, even when
  few of the stored vertices survive. In the translated coordinates
  the test concerns precisely the records with key zero.\<close>

definition rwide_select :: "nat \<Rightarrow> rside tick" where
  "rwide_select fuel = do {
    cap \<leftarrow> step 1 (T div fuel);
    c \<leftarrow> adv mass ps 0 (0,0);
    skip \<leftarrow> step 1 (snd c \<le> cap);
    _ \<leftarrow> step 1 ();
    if skip then tret RMore else rwide_read }"

lemma rwide_select_value:
  assumes "0 < fuel"
  shows "tval (rwide_select fuel) =
    (if fuel * prefix_weight mass ps 0 \<le> T then RMore else tval rwide_read)"
  using assms by (simp add: rwide_select_def adv0(1) less_eq_div_iff_mult_less_eq mult.commute)

lemma rwide_select_time: "ttime (rwide_select fuel) \<le> 122*q + 151"
  using adv0(2)[of mass ps 0] cnt_le[of ps 0] rwide_read_time
  unfolding rwide_select_def tick_simps by (split if_splits; simp only: tick_simps; linarith)

lemma rwide_select_mag:
  assumes C: "rconst B" and H: "8*(T+1) \<le> B"
  shows "tmag (rwide_select fuel) \<le> B" "mag (tval (rwide_select fuel)) \<le> B"
proof -
  have b: "q \<le> B" "vol_pts mass ps \<le> B" "T \<le> B" using C unfolding rconst_def by blast+
  have div: "T div fuel \<le> B" by (rule order_trans[OF div_le_dividend b(3)])
  show "tmag (rwide_select fuel) \<le> B" "mag (tval (rwide_select fuel)) \<le> B"
    using rwide_read_mag[OF C H] adv0_mag[OF b(1,2), of 0] div
    by (simp_all add: rwide_select_def max.bounded_iff split: if_splits)
qed

lemma rwide_select_original:
  assumes records: "ps = rebased (6*D) active" and total: "vol_pts mass active \<le> T"
    and count: "n = wide_blocks L G e" and grid: "S = 4*G*n" and width: "w = D div (4*n)"
    and pos: "0 < L" "0 < G" "0 < T"
    and agree: "\<And>r. r \<le> 7*D \<Longrightarrow> prefix_weight mass active r = m r"
    and cap: "4 * m (7*D) \<le> T"
  defines "pick \<equiv> choose_wide L T G (\<lambda>j. m (wide_radius D S j)) e"
    and "z \<equiv> tval (rwide_select (2^(2^e)))"
  shows "(z = RMore) = (2^(2^e) * m (6*D) \<le> T)"
    "z \<noteq> RMore \<Longrightarrow> \<exists>i. pick = Some i \<and> G \<le> i \<and> i+G \<le> S \<and>
      rabs active z = Side_Light (prefix_ball active (wide_radius D S i))
         (prefix_ball active (wide_radius D S (Suc i))) (prefix_band active (wide_radius D S i) w)"
proof -
  let ?skip = "2^(2^e) * m (6*D) \<le> T"
  have wt: "prefix_weight mass ps 0 = m (6*D)"
    using agree[of "6*D"] by (simp add: records rebased_prefix)
  have result: "z = (if ?skip then RMore else tval rwide_read)"
    unfolding z_def by (subst rwide_select_value) (simp_all only: wt, simp_all)
  have ok: "\<exists>i. pick = Some i \<and> G \<le> i \<and> i+G \<le> S \<and>
      rabs active z = Side_Light (prefix_ball active (wide_radius D S i))
         (prefix_ball active (wide_radius D S (Suc i))) (prefix_band active (wide_radius D S i) w)"
    if "\<not> ?skip"
  proof -
    have strict: "T < 2^(2^e) * m (6*D)" using that by simp
    show ?thesis unfolding pick_def result if_not_P[OF that]
      by (rule wide_original_radii[OF records total count grid width pos _ strict cap]) (rule agree, assumption, blast)
  qed
  show "(z = RMore) = ?skip"
    using ok by (cases ?skip) (simp add: result, auto simp: rabs_def)
  then show "z \<noteq> RMore \<Longrightarrow> \<exists>i. pick = Some i \<and> G \<le> i \<and> i+G \<le> S \<and>
      rabs active z = Side_Light (prefix_ball active (wide_radius D S i))
         (prefix_ball active (wide_radius D S (Suc i))) (prefix_band active (wide_radius D S i) w)"
    by (intro ok) simp
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name rreader.rwide_select};
  val _ = if null (Thm_Deps.all_oracles @{thms rreader.rwide_select_original
       rreader.rwide_select_time rreader.rwide_select_mag})
    then () else error "Unexpected oracle in stored-center selection";
\<close>

end
