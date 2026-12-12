section \<open>The layout returned by the deep constructor\<close>
theory Deep_Constructed
  imports Deep_Attempts Deep_Flat_Division Deep_Recursion
begin

context deep_attempt_context
begin

fun assemble_shape where
  "assemble_shape (Inl nd) = Deep_Heavy nd"
| "assemble_shape (Inr (wide,A,frontier_pieces)) =
     Deep_Frontier (residual_band_node P (2^e) A) wide"

definition constructed_shape where
  "constructed_shape = assemble_shape (the (deep_attempts (2^(2^e)) deep_attempt []))"

theorem constructed_shape_post:
  shows "deep_shape_ok E c P d constructed_shape \<and>
    (\<forall>(B,k)\<in>set (deep_requests constructed_shape).
      call_inv E c B k \<and> B \<subseteq> P \<and> 1 \<le> k \<and> G.vol B+k < G.vol P+d)"
proof -
  obtain result where result: "deep_attempts (2^(2^e)) deep_attempt [] = Some result" "deep_result_ok result"
    using computed_attempts_correct by blast
  have shape: "constructed_shape = assemble_shape result" by (simp add: constructed_shape_def result(1))
  have mass: "0 < G.vol P" using G.vol_pos[OF P(1,2)] by simp
  have d: "1 \<le> d" using diam by simp
  show ?thesis
  proof (cases result)
    case (Inl nd)
    have nd: "node_domain nd = P" "band_lawful E c d nd" "B.kids_ok P (node_kids nd)"
      using result(2) by (simp_all add: deep_result_ok_def Inl)
    have child: "call_inv E c B k \<and> B \<subseteq> P \<and> 1 \<le> k \<and> G.vol B+k < G.vol P+d"
      if hit: "(B,k) \<in> set (node_kids nd)" for B k
    proof -
      have B: "B \<subseteq> P" "1 \<le> k" "k \<le> d" "call_inv E c B k" "8*G.vol B \<le> 7*G.vol P \<or> 2*k \<le> d"
        using nd(3) hit by auto
      have vol: "G.vol B \<le> G.vol P" by (rule G.vol_mono[OF B(1) P(1)])
      show ?thesis using B(1-4) B(5) mass vol by arith
    qed
    show ?thesis using nd(1,2) child by (auto simp: shape Inl)
  next
    case (Inr reached)
    obtain wide A fs where reached: "reached = (wide,A,fs)" by (cases reached) auto
    have wide: "node_domain wide = P" "band_lawful E c d wide" "A \<subseteq> P"
      and div: "computed_division P (2^e) A = Inr fs"
      and wide_kids: "\<forall>(B,k)\<in>set (node_kids wide). B \<noteq> A \<longrightarrow>
          B \<subseteq> P \<and> k = d \<and> 8*G.vol B \<le> 7*G.vol P"
      using result(2) by (simp_all add: deep_result_ok_def Inr reached)
    have A: "A \<subseteq> V" using P(1) wide(3) by blast
    have inv: "call_inv E c A d" by (rule call_inv_mono[OF P(3) wide(3) G.finite_sub[OF P(1)] order_refl])
    let ?residual = "residual_band_node P (2^e) A"
    note layout = residual_band_node_lawful[OF A inv]
    have "(2::nat)^1 \<le> 2^(2^e)" by (rule power_increasing) simp_all
    then have bits: "(2::nat) \<le> 2^(2^e)" by simp
    have residual_kid: "call_inv E c B k \<and> B \<subseteq> P \<and> 1 \<le> k \<and> G.vol B+k < G.vol P+d"
      if hit: "(B,k) \<in> set (node_kids ?residual)" for B k
    proof -
      have B: "B \<subseteq> A" "1 \<le> k" "k \<le> d" "call_inv E c B k" "2^(2^e)*G.vol B \<le> G.vol P"
        using residual_band_node_requests[OF P(1,3) wide(3) div] hit by auto
      have "2*G.vol B \<le> G.vol P" by (rule order_trans[OF mult_le_mono1[OF bits] B(5)])
      then show ?thesis using B(1-4) wide(3) mass by (intro conjI; (assumption | blast | arith))
    qed
    have wide_kid: "call_inv E c B k \<and> B \<subseteq> P \<and> 1 \<le> k \<and> G.vol B+k < G.vol P+d"
      if hit: "(B,k) \<in> set (node_kids wide)" and b: "B \<noteq> A" for B k
    proof -
      have B: "B \<subseteq> P" "k=d" "8*G.vol B \<le> 7*G.vol P" using wide_kids hit b by auto
      have "call_inv E c B d" by (rule call_inv_mono[OF P(3) B(1) G.finite_sub[OF P(1)] order_refl])
      then show ?thesis using B mass d by (intro conjI; (assumption | simp | arith))
    qed
    have result_shape: "constructed_shape = Deep_Frontier ?residual wide" by (simp add: shape Inr reached)
    show ?thesis unfolding result_shape
    proof (intro conjI)
      show "deep_shape_ok E c P d (Deep_Frontier ?residual wide)"
        using wide(1-3) layout by simp
      show "\<forall>(B,k)\<in>set (deep_requests (Deep_Frontier ?residual wide)).
        call_inv E c B k \<and> B \<subseteq> P \<and> 1 \<le> k \<and> G.vol B+k < G.vol P+d"
      proof (intro ballI)
        fix x assume hit: "x \<in> set (deep_requests (Deep_Frontier ?residual wide))"
        obtain B k where x: "x = (B,k)" by (cases x)
        have q: "(B,k) \<in> set (node_kids ?residual) \<or> ((B,k) \<in> set (node_kids wide) \<and> B \<noteq> A)"
          using hit by (simp add: x layout(1))
        show "case x of (B,k) \<Rightarrow>
          call_inv E c B k \<and> B \<subseteq> P \<and> 1 \<le> k \<and> G.vol B+k < G.vol P+d"
          unfolding x prod.case using q residual_kid[of B k] wide_kid[of B k] by blast
      qed
    qed
  qed
qed

end

end
