section \<open>Changing the temporary source in place\<close>
theory Batch_Install
  imports Batch_CSR
begin

definition seed_patch where
  "seed_patch vs j extra = take j vs @ drop j extra"

function tseed_copy :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list tick" where
  "tseed_copy vs off i j a = (if i < j then do {
      a' \<leftarrow> step 3 (a[off+i := vs!i]);
      tseed_copy vs off (Suc i) j a' }
    else step 1 a)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(vs, off, i, j, a). j - i)") auto

declare tseed_copy.simps [simp del]

lemma seed_copy_time: "ttime (tseed_copy vs off i j a) = 3*(j-i) + 1"
proof (induction "j-i" arbitrary: i a)
  case 0 then show ?case by (subst tseed_copy.simps) simp
next
  case (Suc k)
  have i: "i<j" "k=j-Suc i" using Suc.hyps(2) by arith+
  show ?case by (subst tseed_copy.simps) (simp add: i(1) Suc.hyps(1)[OF i(2)] i(2)[symmetric] Suc.hyps(2)[symmetric])
qed

lemma seed_patch_step:
  assumes i: "i < length vs" "i < length extra"
  shows "(base_rows @ seed_patch vs i extra)[length base_rows+i := vs!i] = base_rows @ seed_patch vs (Suc i) extra"
proof -
  have d: "drop i extra = extra!i # drop (Suc i) extra" by (rule Cons_nth_drop_Suc[OF i(2), symmetric])
  show ?thesis unfolding seed_patch_def d take_Suc_conv_app_nth[OF i(1)]
    by (simp add: list_update_append i)
qed

lemma seed_copy_value:
  assumes i: "i \<le> j" and j: "j \<le> length vs" "j \<le> length extra"
  shows "tval (tseed_copy vs (length base_rows) i j (base_rows @ seed_patch vs i extra)) =
    base_rows @ seed_patch vs j extra"
  using i
proof (induction "j-i" arbitrary: i)
  case 0 then show ?case by (subst tseed_copy.simps) simp
next
  case (Suc k)
  have ij: "i<j" "k=j-Suc i" using Suc.hyps(2) by arith+
  note step = seed_patch_step[OF less_le_trans[OF ij(1) j(1)] less_le_trans[OF ij(1) j(2)]]
  show ?case by (subst tseed_copy.simps)
    (simp only: if_P[OF ij(1)] tick_simps step Suc.hyps(1)[OF ij(2) Suc_leI[OF ij(1)]])
qed

definition tseed_install :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
    (nat list \<times> nat list \<times> nat list) tick" where
  "tseed_install vs j N st to mass = do {
     off \<leftarrow> step 1 (st!N);
     targets \<leftarrow> tseed_copy vs off 0 j to;
     hi \<leftarrow> step 1 (off+j);
     row \<leftarrow> step 1 (N+1);
     starts \<leftarrow> step 1 (st[row:=hi]);
     debit \<leftarrow> step 1 (j+1);
     weights \<leftarrow> step 1 (mass[N:=debit]);
     tret (starts,targets,weights) }"

lemma seed_install_time: "ttime (tseed_install vs j N st to mass) = 3*j+7"
  by (simp add: tseed_install_def seed_copy_time)

context seed_rows
begin

lemma install_value:
  assumes j: "j \<le> length vs" "j \<le> N"
  shows "tval (tseed_install vs j N st' to' mass') =
    (st @ [length to+j, length to+N], to @ seed_patch vs j extra, mass @ [Suc j,Suc N])"
proof -
  have l: "j \<le> length extra" using len j by simp
  have cp: "tval (tseed_copy vs (length to) 0 j to') = to @ seed_patch vs j extra"
    using seed_copy_value[OF zero_le j(1) l, where base_rows=to] by (simp add: seed_patch_def)
  show ?thesis unfolding tseed_install_def tick_simps old_offset[OF order_refl] csr(3) cp
    by (simp add: list_update_append csr(1) len(1))
qed

lemma installed_rows:
  assumes j: "j \<le> length vs" "j \<le> N" and valid: "set (take j vs) \<subseteq> {..<N}"
  shows "seed_rows N st to eid cst mass (seed_patch vs j extra) j"
    "take j (seed_patch vs j extra) = take j vs"
proof -
  have l: "length (seed_patch vs j extra) = N" using len j unfolding seed_patch_def by simp
  have old: "set (drop j extra) \<subseteq> {..<N}" using spare set_drop_subset[of j extra] by blast
  show "seed_rows N st to eid cst mass (seed_patch vs j extra) j"
    by unfold_locales (use csr heads row len(1) l j(2) valid old in \<open>auto simp: seed_patch_def\<close>)
  show "take j (seed_patch vs j extra) = take j vs" using j by (simp add: seed_patch_def take_append)
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name tseed_install};
  val _ = if null (Thm_Deps.all_oracles @{thms seed_rows.installed_rows seed_rows.install_value seed_install_time})
    then () else error "Unexpected oracle while installing the seed row";
\<close>


lemma seed_copy_mag:
  assumes v: "mag vs \<le> B" and a: "mag a \<le> B" and j: "j \<le> length vs"
  shows "tmag (tseed_copy vs off i j a) \<le> B \<and> mag (tval (tseed_copy vs off i j a)) \<le> B"
  using a
proof (induction "j-i" arbitrary: i a)
  case 0 then show ?case by (simp add: tseed_copy.simps)
next
  case (Suc k)
  have i: "i < j" "k = j-Suc i" using Suc.hyps(2) by arith+
  have a': "mag (a[off+i:=vs!i]) \<le> B"
    by (rule mag_update_le[OF Suc.prems mag_nth_le[OF v less_le_trans[OF i(1) j]]])
  show ?case using Suc.hyps(1)[OF i(2) a'] a'
    by (simp only: tseed_copy.simps[of vs off i] if_P[OF i(1)] tmag_simps tick_simps max.bounded_iff; blast)
qed

lemma seed_install_mag:
  assumes data: "mag vs \<le> B" "mag st \<le> B" "mag to \<le> B" "mag mass \<le> B"
    and j: "j \<le> length vs" "j \<le> N" and bound: "N+1 \<le> B" "st!N+j \<le> B"
  shows "tmag (tseed_install vs j N st to mass) \<le> B"
proof -
  have sizes: "st!N \<le> B" "j+1 \<le> B" using bound j by arith+
  have updates: "mag (st[N+1:=st!N+j]) \<le> B" "mag (mass[N:=j+1]) \<le> B"
    by (intro mag_update_le data; simp only: mag_nat_def bound sizes)+
  note cp = seed_copy_mag[OF data(1,3) j(1), where off="st!N" and i=0]
  show ?thesis unfolding tseed_install_def tick_simps tmag_simps mag_simps max.bounded_iff
    using sizes bound cp updates by blast
qed
end
