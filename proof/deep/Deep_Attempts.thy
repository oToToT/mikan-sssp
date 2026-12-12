section \<open>Computing the deep restart result\<close>
theory Deep_Attempts
  imports Deep_Wide_Stage Deep_Division Deep_Heavy
begin

locale deep_attempt_context = band_csr +
  fixes P :: "nat set" and e :: nat
  assumes P: "P \<subseteq> V" "P \<noteq> {}" "call_inv E c P d"
    and grid: "D = d div 32"
begin

interpretation WideTraces: csr_regions V mass L N st to eid cst E c "4*D" d arrange
  by (rule csr_regions_axioms)

interpretation Wide: deep_wide_stage E c P mass D L B.bG e "\<lambda>out u. ending_points out P u"
  by (rule deep_wide_stage.intro)
     (use G.finite_sub[OF P(1)] G.vol_pos[OF P(1,2)] B.params_pos
        WideTraces.region_points(1)[OF P(1)] in \<open>auto simp: G.vol_def\<close>)

interpretation Restart: wide_restarts P "(!) mass" "2^e" D "walk_radius E c P"
  by (rule wide_restarts.intro[OF G.finite_sub[OF P(1)] _ walk_radius_directed])
     (use G.vol_pos[OF P(1,2)] in \<open>simp add: G.vol_def\<close>)

abbreviation "attempt_region cs \<equiv> Wide.wide_rest cs"

definition deep_attempt where
  "deep_attempt cs =
    (let A = Wide.wide_rest cs in
     case computed_division P (2^e) A of
       Inr frontier_pieces \<Rightarrow> Inr (Inr (Wide.wide_node cs d, A, frontier_pieces))
     | Inl (Z,u) \<Rightarrow>
         if 4*prefix_weight mass (ending_points True P u) (7*D) \<le> G.vol P then Inl (Z,u,True)
         else if 4*prefix_weight mass (ending_points False P u) (7*D) \<le> G.vol P then Inl (Z,u,False)
         else Inr (Inl (computed_ending b P u)))"

definition attempt_centers_ok where
  "attempt_centers_ok cs \<longleftrightarrow> Restart.stored_ok cs \<and> Wide.wide_centers_ok cs"

lemma attempt_region_sub:
  assumes "attempt_centers_ok cs"
  shows "attempt_region cs \<subseteq> P"
  using Wide.wide_stage_post(1) assms unfolding attempt_centers_ok_def Restart.remainder_ok_def by blast

lemma attempt_step:
  assumes ok: "attempt_centers_ok cs" and run: "deep_attempt cs = Inl z"
  shows "attempt_centers_ok (z#cs)"
proof -
  obtain Y u out where z: "z = (Y,u,out)" by (cases z) auto
  let ?A = "Wide.wide_rest cs"
  let ?run = "computed_division P (2^e) ?A"
  have stored: "Restart.stored_ok cs" and good: "Wide.wide_centers_ok cs"
    using ok by (simp_all add: attempt_centers_ok_def)
  have rem: "Restart.remainder_ok cs ?A" by (rule Wide.wide_stage_post(1)[OF good])
  have A: "?A \<subseteq> P" using rem unfolding Restart.remainder_ok_def by blast
  have div: "?run = Inl (Y,u)" and small: "4*prefix_weight mass (ending_points out P u) (7*D) \<le> G.vol P"
    using run unfolding deep_attempt_def Let_def z by (auto split: sum.splits prod.splits if_splits)
  have Q: "Y \<subseteq> ?A" "G.vol P < 2^(2^e)*G.vol Y" "u \<in> Y"
    "directed_balls.compact_at (walk_radius E c P) D u Y"
    using computed_division_post[where depth_bits="2^e", OF P(1,3) A] by (simp_all only: div sum.case prod.case; blast)+
  have u: "u \<in> P" using Q A by blast
  have stored': "Restart.stored_ok ((Y,u,out)#cs)"
    by (rule Restart.store[OF stored rem Q(1,4)]) (use Q(2) in \<open>simp add: G.vol_def\<close>)
  interpret S: settled_balls E c P u out "4*D" mass "ending_points out P u"
    by (rule WideTraces.region_points(1)[OF P(1) u])
  have space: "7*D \<le> 2*(4*D)" by simp
  have good': "Wide.wide_centers_ok ((Y,u,out)#cs)"
    using good small u S.prefix_facts(2)[OF space] by (simp add: Wide.wide_centers_ok_def G.vol_def)
  show ?thesis using stored' good' by (simp add: attempt_centers_ok_def z)
qed

definition deep_result_ok where
  "deep_result_ok result \<longleftrightarrow> (case result of
      Inl node \<Rightarrow> node_domain node = P \<and> band_lawful E c d node \<and> B.kids_ok P (node_kids node)
    | Inr (node,A,frontier_pieces) \<Rightarrow>
        node_domain node = P \<and> band_lawful E c d node \<and>
        (A,d) \<in> set (node_kids node) \<and> A \<subseteq> P \<and>
        (\<forall>(B,k)\<in>set (node_kids node). B \<noteq> A \<longrightarrow>
          B \<subseteq> P \<and> k = d \<and> 8*G.vol B \<le> 7*G.vol P) \<and>
        computed_division P (2^e) A = Inr frontier_pieces \<and>
        padded_refinement E c (min B.lt B.ht) A (map fst frontier_pieces) \<and>
        (\<forall>(Q,q)\<in>set frontier_pieces. Q \<subseteq> A \<and> 2^(2^e)*G.vol Q \<le> G.vol P))"

lemma attempt_finished:
  assumes ok: "attempt_centers_ok cs" and run: "deep_attempt cs = Inr result"
  shows "deep_result_ok result"
proof -
  let ?A = "Wide.wide_rest cs"
  let ?run = "computed_division P (2^e) ?A"
  have good: "Wide.wide_centers_ok cs" using ok by (simp add: attempt_centers_ok_def)
  have A: "?A \<subseteq> P" by (rule attempt_region_sub[OF ok])
  note div = computed_division_post[where depth_bits="2^e", OF P(1,3) A]
  show ?thesis
  proof (cases ?run)
    case (Inl compact)
    obtain Z u where compact: "compact = (Z,u)" by (cases compact)
    have u: "u \<in> P" using div A Inl unfolding compact by auto
    have result: "result = Inl (computed_ending b P u)"
      and big: "G.vol P < 4*prefix_weight mass (ending_points out P u) (7*D)" for out
      using run by (cases out; auto simp: deep_attempt_def Let_def Inl compact split: if_splits)+
    show ?thesis using computed_ending_post[OF P(1) u P(3) b_pos L_band grid big]
      unfolding result deep_result_ok_def by simp
  next
    case (Inr frontier_pieces)
    have result: "result = Inr (Wide.wide_node cs d, ?A, frontier_pieces)"
      using run by (simp add: deep_attempt_def Let_def Inr)
    have mass_cap: "sum ((!) mass) P \<le> 2^L" using G.vol_le[OF P(1)] unfolding G.vol_def .
    have children: "(\<forall>(B,k)\<in>set (node_kids (Wide.wide_node cs d)). B \<noteq> ?A \<longrightarrow>
      B \<subseteq> P \<and> k = d \<and> 8*G.vol B \<le> 7*G.vol P)"
      using Wide.wide_children_post[OF good mass_cap subset_refl, where d=d]
      by (simp add: Wide.wide_node_def deep_band_node_def G.vol_def Let_def; blast)
    show ?thesis using Wide.wide_node_post[OF good D_lower] children div Inr A
      unfolding result deep_result_ok_def by simp
  qed
qed

lemma attempt_empty: "attempt_centers_ok []"
  by (simp add: attempt_centers_ok_def Restart.stored_ok_def Wide.wide_centers_ok_def)

theorem computed_attempts_correct:
  "\<exists>result. deep_attempts (2^(2^e)) deep_attempt [] = Some result \<and> deep_result_ok result"
proof (rule Restart.deep_attempts_correct[where state_ok=attempt_centers_ok])
  show "Restart.stored_ok cs" if "attempt_centers_ok cs" for cs
    using that unfolding attempt_centers_ok_def by (rule conjunct1)
  show "attempt_centers_ok []"
    by (rule attempt_empty)
  show "attempt_centers_ok (z#cs)" if "attempt_centers_ok cs" "deep_attempt cs = Inl z" for cs z
    by (rule attempt_step[OF that])
  show "deep_result_ok result" if "attempt_centers_ok cs" "deep_attempt cs = Inr result" for cs result
    by (rule attempt_finished[OF that])
qed

end

end
