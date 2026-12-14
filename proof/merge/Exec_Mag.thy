section \<open>Magnitudes: the trial and the label restrictions of a call\<close>
theory Exec_Mag
  imports Exec_RAM Merge_Mag
begin

text \<open>Gauss--Seidel labels stay in \<open>[-2n, 0]\<close>: a label only drops, and never below the floor
  \<open>-2n\<close>. The index array holds positions in the region, the edge list positions and edge
  numbers.\<close>

lemma len_le_N: "distinct vs \<Longrightarrow> set vs \<subseteq> {..<N} \<Longrightarrow> length vs \<le> N"
  using distinct_card[of vs] card_mono[of "{..<N}" "set vs"] by simp

subsection \<open>Restrictions\<close>

text \<open>The squeeze array is never cleared, but it only receives squeezed labels of sorted
  label lists of at most \<open>N\<close> vertices, so its entries stay in \<open>[-2N, 0]\<close>.\<close>

lemma zip_fst_mem: "p \<in> set (zip xs ys) \<Longrightarrow> fst p \<in> set xs"
  by (cases p) (auto dest: set_zip_leftD)

lemma zip_snd_mem: "p \<in> set (zip xs ys) \<Longrightarrow> snd p \<in> set ys"
  by (cases p) (auto dest: set_zip_rightD)

lemma srt_set:
  assumes "src_ok N z"
  shows "set (srt z) = set (zip (fst z) (snd z))" "length (srt z) = length (fst z)"
proof -
  have r': "\<forall>x\<in>set (zip (fst z) (snd z)). - int (2 * length (fst z)) \<le> snd x \<and> snd x \<le> 0"
    using assms by (auto simp: src_ok_def dest: set_zip_rightD)
  have m: "mset (srt z) = mset (zip (fst z) (snd z))" using bsort_spec(1)[OF r'] by (simp add: srt_def)
  show "set (srt z) = set (zip (fst z) (snd z))" using arg_cong[OF m, of set_mset] by simp
  have "length (srt z) = length (zip (fst z) (snd z))" using arg_cong[OF m, of size] by simp
  then show "length (srt z) = length (fst z)" using assms by (simp add: src_ok_def)
qed

lemma src_len: "src_ok N z \<Longrightarrow> length (fst z) \<le> N"
  unfolding src_ok_def by (intro len_le_N) simp_all

lemma srt_mag:
  assumes z: "src_ok N z"
  shows "mag (srt z) \<le> 2 * N"
  unfolding mag_list_le srt_set(1)[OF z]
proof
  fix p assume p: "p \<in> set (zip (fst z) (snd z))"
  have a: "fst p < N" using zip_fst_mem[OF p] z by (auto simp: src_ok_def)
  have b: "- 2 * int (length (fst z)) \<le> snd p \<and> snd p \<le> 0" using zip_snd_mem[OF p] z by (simp add: src_ok_def)
  have l: "length (fst z) \<le> N" by (rule src_len[OF z])
  have c: "mag (snd p) \<le> 2 * N" unfolding mag_int_le using b l by simp
  have mp: "mag p = max (mag (fst p)) (mag (snd p))" by (cases p) simp
  show "mag p \<le> 2 * N" unfolding mp using a c by simp
qed

end
