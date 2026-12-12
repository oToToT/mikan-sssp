section \<open>Numbering the exact leaves in place\<close>
theory Deep_Number
  imports "Mikan_Deep.Deep_Slots" "Mikan_RAM.Trial_Mag" Deep_Audit
begin

text \<open>The outer array alternates cores and bands. Initially every tag
  is zero. Store the one-based child index in every even slot, leaving
  the odd slots untouched. A zero still denotes a band, even when its
  vertex list is empty.\<close>

fun core_prefix :: "nat \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> (nat \<times> 'a) list" where
  "core_prefix j 0 xs = map (Pair 0) xs"
| "core_prefix j (Suc n) [] = []"
| "core_prefix j (Suc n) [A] = [(Suc j,A)]"
| "core_prefix j (Suc n) (A#B#xs) = (Suc j,A)#(0,B)#core_prefix (Suc j) n xs"

lemma core_values: "map snd (core_prefix j i xs) = xs"
  by (induction j i xs rule: core_prefix.induct) (simp_all add: comp_def)

lemma core_length [simp]: "length (core_prefix j i xs) = length xs"
  using arg_cong[OF core_values[of j i xs], of length] by simp

lemma core_next:
  assumes "2*i < length xs"
  shows "core_prefix j (Suc i) xs = (core_prefix j i xs)[2*i := (Suc (j+i),xs ! (2*i))]"
  using assms
proof (induction i arbitrary: j xs)
  case 0
  obtain A ys where xs: "xs = A#ys" using 0 by (cases xs) auto
  show ?case by (cases ys) (simp_all add: xs)
next
  case (Suc i)
  obtain A zs where "xs = A#zs" using Suc.prems by (cases xs) auto
  then obtain B ys where xs: "xs = A#B#ys" using Suc.prems by (cases zs) auto
  have "2*i < length ys" using Suc.prems by (simp add: xs)
  then show ?case using Suc.IH by (simp add: xs)
qed

definition decode_core where
  "decode_core z = (if fst z = (0::nat) then None else Some (fst z - 1),snd z)"

lemma core_decode:
  "length xs \<le> 2*n \<Longrightarrow> map decode_core (core_prefix j n xs) = number_cores j xs"
  by (induction j n xs rule: core_prefix.induct) (simp_all add: decode_core_def)

fun rnumber_loop :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> (nat \<times> nat list) list tick" where
  "rnumber_loop 0 i a = step 1 a"
| "rnumber_loop (Suc n) i a = do {
     b \<leftarrow> step 8 (a[2*i := (Suc i,snd (a ! (2*i)))]);
     rnumber_loop n (Suc i) b }"

abbreviation "rnumber n \<equiv> rnumber_loop n 0"

lemma rnumber_loop_value:
  assumes "2*(i+n) \<le> Suc (length xs)"
  shows "tval (rnumber_loop n i (core_prefix 0 i xs)) = core_prefix 0 (i+n) xs"
  using assms
proof (induction n arbitrary: i)
  case 0 then show ?case by simp
next
  case (Suc n)
  have i: "2*i < length xs" using Suc.prems by simp
  have v: "snd (core_prefix 0 i xs ! (2*i)) = xs ! (2*i)"
    using nth_map[of "2*i" "core_prefix 0 i xs" snd] i by (simp add: core_values)
  have ih: "2*(Suc i+n) \<le> Suc (length xs)" using Suc.prems by simp
  show ?case by (simp only: rnumber_loop.simps tick_simps v core_next[OF i, of 0, simplified, symmetric]
      Suc.IH[OF ih] add_Suc_right add_Suc)
qed

lemma rnumber_value:
  "2*n \<le> Suc (length xs) \<Longrightarrow> tval (rnumber n (map (Pair 0) xs)) = core_prefix 0 n xs"
  using rnumber_loop_value[of 0 n xs] by simp

lemma rnumber_time: "ttime (rnumber_loop n i os) = 8*n+1"
  by (induction n arbitrary: i os) simp_all

lemma rnumber_mag:
  assumes len: "2*(i+n) \<le> Suc (length os)" and n: "i+n \<le> B" and m: "mag os \<le> B"
  shows "tmag (rnumber_loop n i os) \<le> B \<and> mag (tval (rnumber_loop n i os)) \<le> B"
  using assms
proof (induction n arbitrary: i os)
  case 0 then show ?case by simp
next
  case (Suc n)
  have lt: "2*i < length os" "Suc i \<le> B" using Suc.prems by simp_all
  have v: "mag (snd (os ! (2*i))) \<le> B" using mag_nth_le[OF Suc.prems(3) lt(1)]
    by (cases "os ! (2*i)") auto
  let ?a = "os[2*i := (Suc i,snd (os ! (2*i)))]"
  have up: "mag ?a \<le> B" by (rule mag_update_le[OF Suc.prems(3)]) (simp add: lt v)
  have bounds: "2*(Suc i + n) \<le> Suc (length ?a)" "Suc i+n \<le> B" using Suc.prems by simp_all
  show ?case using Suc.IH[OF bounds up] up by simp
qed

lemma deep_outer_length:
  "Suc (length (pieces w (deep_exact A plan))) = 2*length (deep_children Q plan)"
proof (induction plan arbitrary: A Q)
  case (Deep_Leaf d) show ?case by simp
next
  case (Deep_Cut h r out p lo hi)
  note left = Deep_Cut.IH(1)[of "{v\<in>A. h v \<le> r}" "low_pad Q h r out p"]
  note right = Deep_Cut.IH(2)[of "{v\<in>A. r < h v}" "high_pad Q h r out p"]
  show ?case using left right by (simp; arith)
qed

context band_csr
begin

lemma residual_outer_length:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and run: "computed_division X depth_bits A = Inr fs" and b: "6 \<le> b"
    and sets: "map set xs = residual_outer_sets depth_bits (G.vol X) (8*depth_bits) A A"
  shows "Suc (length xs) = 2*length fs"
proof -
  let ?p = "residual_plan X depth_bits (8*depth_bits) A"
  have cs: "deep_children A ?p = map (frontier_child d) fs"
    using residual_node_children[OF X inv A run]
    by (simp only: residual_band_node_def deep_band_node_def band_node.sel)
  have left: "length xs = length (pieces (min B.lw B.hw) (deep_exact A ?p))"
    using arg_cong[OF sets, of length]
    by (simp only: length_map residual_outer_sets_correct[OF subset_trans[OF A X] subset_refl B.residual_grid_order[OF b]])
  show ?thesis by (simp only: left deep_outer_length[where Q=A] cs length_map)
qed

end

context band_ram
begin

lemma number_fits:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and run: "computed_division X depth_bits A = Inr fs" and b: "6 \<le> b"
    and sets: "map set xs = residual_outer_sets depth_bits (G.vol X) (8*depth_bits) A A"
    and C: "bconst B"
  shows "length xs \<le> B" "length fs \<le> B" "8*G.vol A + 4 \<le> B"
proof -
  have T: "G.vol A \<le> Tm" using G.vol_mono[OF subset_trans[OF A X] subset_refl] Tm by arith
  show width: "8*G.vol A + 4 \<le> B"
    using bconst_T[OF C T] by (simp only: algebra_simps; linarith)
  note k = residual_slots[OF X inv A run]
  show "length xs \<le> B" "length fs \<le> B" using k width residual_outer_length[OF X inv A run b sets] by arith+
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name rnumber_loop}
  val _ = if null (Thm_Deps.all_oracles @{thms rnumber_value rnumber_time rnumber_mag core_decode
      band_csr.residual_outer_length band_ram.number_fits}) then () else error "Unexpected oracle in the numbering loop"
\<close>

end
