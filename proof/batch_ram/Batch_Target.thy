section \<open>Supplying a surviving target to the paired search\<close>
theory Batch_Target
  imports Batch_Slices
begin

context band_ram
begin

lemma live_target:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and U: "U \<subseteq> A"
    and M: "0 < G.vol X" and b: "6 \<le> b"
    and Z: "Z \<in> set (targets X (2^batch_exponent b) A)" and go: "G.vol Z < 2*G.vol (Z \<inter> U)"
    and data: "length mass = N" "length a = N" "\<And>v. v \<in> set a \<Longrightarrow> v < N"
    and ua: "U = {v. v < Suc (Suc N) \<and> ua!v}" "length ua = Suc (Suc N)" "Tm < length btab"
    and list: "j \<le> length vs" "distinct (take j vs)" "set (take j vs) = Z \<inter> U"
  shows "batch_instance V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm X U (seed_patch vs j a) j ua"
proof -
  let ?e = "batch_exponent b"
  have large: "G.vol X < 2^(2^?e+1) * G.vol Z" using target_compact[OF X inv A Z] by blast
  have e: "2 \<le> (2::nat)^?e" using power_increasing[OF batch_exponent_choice(1)[OF b], of "2::nat"] by simp
  have surv: "G.vol X < G.vol (Z \<inter> U) * 2^(2^Suc ?e)" by (rule seed_deficit[OF e large go])
  have old: "set (drop j a) \<subseteq> {..<N}" using data(3) set_drop_subset[of j a] by blast
  have valid: "set (take j vs) \<subseteq> {..<N}" unfolding list(3) using U A X region by blast
  have j: "j \<le> N" using card_mono[OF finite_lessThan valid] distinct_card[OF list(2)] list(1) by simp
  have patch: "take j (seed_patch vs j a) = take j vs" using list(1) by (simp add: seed_patch_def take_append)
  have len: "length (seed_patch vs j a) = N" unfolding seed_patch_def using list(1) data(2) j by simp
  have spare: "v < N" if "v \<in> set (seed_patch vs j a)" for v
    using that old valid unfolding seed_patch_def by auto
  have table: "G.vol X < length btab"
    by (rule le_less_trans[OF order_trans[OF G.vol_mono[OF X subset_refl] Tm] ua(3)])
  have rem: "U \<subseteq> X" by (rule subset_trans[OF U A])
  have live: "set (take j (seed_patch vs j a)) \<subseteq> U"
    and start: "G.vol X < G.vol (set (take j (seed_patch vs j a))) * 2^(2^Suc ?e)"
    and uniq: "distinct (take j (seed_patch vs j a))"
    unfolding patch list(3) by (rule Int_lower2, rule surv, rule list(2))
  show ?thesis
    by (rule batch_instance.intro[OF band_ram_axioms batch_instance_axioms.intro[OF X rem live b M start
      data(1) len j ua(2) table spare uniq ua(1)]])
qed

end

end
