section \<open>Testing one direction of a proposed restart center\<close>
theory Deep_Center
  imports Deep_Audit "Mikan_RAM.Heavy_RAM"
begin

text \<open>The two searches at the center use the entire region. For each
  direction we need only the weight of the prefix through radius \<open>7*D\<close>.
  Divide the volume before comparing so that even a full prefix needs
  no larger accumulator than the volume itself.\<close>

definition tdeep_light :: "nat list \<Rightarrow> helem list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool tick" where
  "tdeep_light mass ps D T = do {
     radius \<leftarrow> step 1 (7*D);
     cap \<leftarrow> step 1 (T div 4);
     cursor \<leftarrow> adv mass ps radius (0,0);
     step 1 (snd cursor \<le> cap) }"

lemma tdeep_light_value:
  "tval (tdeep_light mass ps D T) = (4 * prefix_weight mass ps (7*D) \<le> T)"
  by (simp add: tdeep_light_def adv0(1) less_eq_div_iff_mult_less_eq mult.commute)

lemma tdeep_light_time:
  "ttime (tdeep_light mass ps D T) \<le> 6 * length ps + 6"
  using adv0(2)[of mass ps "7*D"] cnt_le[of ps "7*D"]
  unfolding tdeep_light_def tick_simps by linarith

lemma tdeep_light_mag:
  assumes "length ps \<le> B" "vol_pts mass ps \<le> B" "7*D \<le> B" "T \<le> B"
  shows "tmag (tdeep_light mass ps D T) \<le> B"
  using adv0_mag[OF assms(1,2), of "7*D"] assms(3) le_trans[OF div_le_dividend assms(4), of 4]
  by (simp add: tdeep_light_def)

context band_ram
begin

text \<open>Run the existing full search at scale \<open>4*delta\<close>.
  Its agreement with the abstract search holds through \<open>8*delta\<close>.
  This covers the prefix needed by \<open>deep_attempt\<close> even if the
  records at equal distances occur in different orders.\<close>

lemma deep_center_search:
  fixes out :: bool and search_tick
  assumes grid: "D = 4*delta" and P: "P \<subseteq> V" "s \<in> P" "marked ua = P" "T = G.vol P"
    and lab: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t"
    and Q: "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
  defines "search_tick \<equiv> search_ram.rsearch (st out) (to out) (eid out) cst
       (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb T lab seen q"
    and "ps \<equiv> fst (snd (snd (snd (tval search_tick))))"
  shows "tval (tdeep_light mass ps delta T) =
           (4 * prefix_weight mass (points out P s) (7*delta) \<le> G.vol P)"
    "ttime search_tick + ttime (tdeep_light mass ps delta T) \<le> (SC + 6) * (T + 1)"
proof -
  note S = full_search[where out=out, OF P lab Q, folded search_tick_def ps_def]
  have radius: "7*delta \<le> 2*D" unfolding grid by simp
  show "tval (tdeep_light mass ps delta T) =
           (4 * prefix_weight mass (points out P s) (7*delta) \<le> G.vol P)"
    unfolding tdeep_light_value using S(1)[OF radius] P(4) by simp
  have scan: "ttime (tdeep_light mass ps delta T) \<le> 6 * T + 6"
    by (rule order.trans[OF tdeep_light_time], rule add_right_mono, rule mult_le_mono2[OF S(4)])
  show "ttime search_tick + ttime (tdeep_light mass ps delta T) \<le> (SC + 6) * (T + 1)"
    by (subst distrib_right, rule add_mono[OF S(11)]) (rule order.trans[OF scan], simp add: distrib_left)
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name tdeep_light};
  val _ = if null (Thm_Deps.all_oracles @{thms tdeep_light_value tdeep_light_time tdeep_light_mag
      band_ram.deep_center_search}) then () else error "Unexpected oracle in the restart test";
\<close>

end
