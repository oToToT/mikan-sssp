section \<open>Reusing a reserved row in both graph directions\<close>
theory Batch_CSR
  imports Batch_Probe
begin

text \<open>The first extra vertex is the temporary source. A second,
  unreachable vertex owns the unused tail of the reserved space.
  This keeps every array at a fixed length. To change the seed set,
  overwrite its prefix, one row boundary and the source mass. Even
  the unused tail may contain old vertex numbers.\<close>

locale seed_rows =
  fixes N :: nat and st to eid :: "nat list" and cst :: "int list" and mass :: "nat list"
    and extra :: "nat list" and count :: nat
  assumes csr: "length st = Suc N" "sorted st" "st!N = length to" "length eid = length to"
    and heads: "\<And>i. i < length to \<Longrightarrow> to!i < N \<and> eid!i < length cst"
    and row: "\<And>v. v < N \<Longrightarrow> deg st v < mass!v"
    and len: "length mass = N" "length extra = N" "count \<le> N"
    and spare: "\<And>v. v \<in> set extra \<Longrightarrow> v < N"
begin

abbreviation "size' \<equiv> Suc (Suc N)"
abbreviation "st' \<equiv> st @ [length to + count,length to + N]"
abbreviation "to' \<equiv> to @ extra"
abbreviation "eid' \<equiv> eid @ replicate N (length cst)"
abbreviation "cst' \<equiv> cst @ [0]"
abbreviation "mass' \<equiv> mass @ [Suc count, Suc N]"
abbreviation "read_mass \<equiv> mass @ [0,0]"
abbreviation "sources \<equiv> set (take count extra)"

lemma old_offset: "i \<le> N \<Longrightarrow> st'!i = st!i" using csr(1) by (simp add: nth_append)
lemma new_offsets: "st'!Suc N = length to + count" "st'!size' = length to + N"
  by (simp_all add: nth_append csr(1))

lemma old_edges: "v<N \<Longrightarrow> out_edges st' v = out_edges st v"
  unfolding out_edges_def by (simp add: old_offset less_imp_le_nat)

lemma source_edges: "out_edges st' N = [length to..<length to+count]"
  unfolding out_edges_def by (simp only: new_offsets old_offset[OF order_refl] csr(3))

lemma original: "mass'!v = mass!v" "read_mass!v = mass!v" if "v<N"
  using that by (simp_all add: nth_append len(1))
lemma source_mass: "mass'!N = Suc count" "read_mass!N = 0"
  by (simp_all add: nth_append len(1))

lemma degrees: "v < size' \<Longrightarrow> deg st' v < mass'!v"
proof -
  assume "v < size'"
  then consider "v < N" | "v = N" | "v = Suc N" by arith
  then show ?thesis
  proof cases
    case 1 then show ?thesis using row[OF 1] by (simp add: deg_def original old_edges)
  next
    case 2 then show ?thesis by (simp add: deg_def source_edges source_mass)
  next
    case 3 then show ?thesis by (simp add: deg_def out_edges_def new_offsets nth_append len(1) csr(1))
  qed
qed

lemma new_search:
  "bsearch size' st' to' eid' cst' N (int (2*D))"
proof
  show "length st' = Suc size'" "st'!size' = length to'" "length eid' = length to'"
    by (simp_all add: csr new_offsets len)
  have old_bound: "i \<le> length to" if mem: "i \<in> set st" for i
  proof -
    obtain j where j: "j < length st" "i = st!j" using mem by (auto simp: in_set_conv_nth)
    have "st!j \<le> st!N" by (rule sorted_nth_mono[OF csr(2)]) (use j csr(1) in simp_all)
    then show ?thesis by (simp only: j(2) csr(3))
  qed
  show "sorted st'" using csr(2) len(3) old_bound by (auto simp: sorted_append intro: order_trans[OF old_bound le_add1])
  show "to'!i < size' \<and> eid'!i < length cst'" if a: "i < length to'" for i
  proof (cases "i < length to")
    case True then show ?thesis using heads[OF True] by (simp add: nth_append csr(4))
  next
    case False
    have j: "i-length to < length extra" using a False by simp
    have "extra!(i-length to) < N" by (rule spare[OF nth_mem[OF j]])
    then show ?thesis using j False by (simp add: nth_append csr(4) len(2))
  qed
qed simp_all

end


context seed_rows
begin

lemma source_slice:
  "(\<exists>i\<in>set (out_edges st' N). y=to'!i \<and> k=max 0 (cst'!(eid'!i))) \<longleftrightarrow>
    y \<in> sources \<and> k = 0"
proof -
  have slot: "to'!(length to+j) = extra!j" "cst'!(eid'!(length to+j)) = 0" if "j<count" for j
    using that len(3) by (simp_all add: nth_append csr(4))
  show ?thesis
  proof
    assume "\<exists>i\<in>set (out_edges st' N). y=to'!i \<and> k=max 0 (cst'!(eid'!i))"
    then obtain i where i: "length to \<le> i" "i < length to + count" "y=to'!i" "k=max 0 (cst'!(eid'!i))"
      by (auto simp: source_edges)
    let ?j = "i-length to"
    have j: "?j < count" "length to+?j = i" using i by arith+
    have "extra ! ?j \<in> sources" using nth_mem[of ?j "take count extra"] j(1) len by (simp add: nth_take)
    then show "y \<in> sources \<and> k=0" using slot[OF j(1), unfolded j(2)] i(3,4) by simp
  next
    assume "y \<in> sources \<and> k=0"
    then obtain j where j: "j<count" "y = extra!j" "k=0"
      by (auto simp: in_set_conv_nth nth_take)
    show "\<exists>i\<in>set (out_edges st' N). y=to'!i \<and> k=max 0 (cst'!(eid'!i))"
      by (intro bexI[of _ "length to+j"]) (use j slot[OF j(1)] in \<open>simp_all add: source_edges\<close>)
  qed
qed

end

context seed_rows
begin

lemma old_slice:
  assumes x: "x<N"
  shows "(\<exists>i\<in>set (out_edges st' x). y=to'!i \<and> k=max 0 (cst'!(eid'!i))) \<longleftrightarrow>
    (\<exists>i\<in>set (out_edges st x). y=to!i \<and> k=max 0 (cst!(eid!i)))"
proof -
  have e: "i < length to" if "i \<in> set (out_edges st x)" for i
  proof -
    have "st!Suc x \<le> st!N" by (rule sorted_nth_mono[OF csr(2)]) (use x csr(1) in simp_all)
    then show ?thesis using that by (auto simp: out_edges_def csr(3))
  qed
  show ?thesis unfolding old_edges[OF x]
    by (rule bex_cong[OF refl]) (use heads e in \<open>auto simp: nth_append csr(4)\<close>)
qed

theorem augmented_source:
  assumes U: "U \<subseteq> {..<N}" and S: "sources \<subseteq> U"
    and entries: "\<And>x y k. x \<in> U \<Longrightarrow> y \<in> U \<Longrightarrow>
      (\<exists>i\<in>set (out_edges st x). y=to!i \<and> k=max 0 (cst!(eid!i))) =
      ((if out then (x,y) \<in> E else (y,x) \<in> E) \<and> k=int (nat (if out then c x y else c y x)))"
  shows "batch_source size' st' to' eid' cst' U mass' N D E c sources out"
proof -
  fix t :: nat
  interpret Q: bsearch size' st' to' eid' cst' "\<lambda>v. v \<in> U" mass' N "int (2*D)" t
    by (rule new_search)
  have arc: "(x,y,k) \<in> set Q.A \<longleftrightarrow> y \<in> U \<and>
     (\<exists>i\<in>set (out_edges st' x). y=to'!i \<and> k=max 0 (cst'!(eid'!i)))" if "x < size'" for x y k
    using that unfolding Q.in_A Q.blen_def by blast
  show ?thesis
  proof
    show "U \<subseteq> {..<size'}" "N \<notin> U" using U by auto
    show "sources \<subseteq> U" by (rule S)
    show "deg st' v < mass'!v" if "v < size'" for v by (rule degrees[OF that])
    show "(N,y,k) \<in> set Q.A \<longleftrightarrow> y \<in> sources \<and> k=0" for y k
      using arc[of N y k] S source_slice[of y k] by auto
    fix x y k assume x: "x \<in> U"
    have less: "x<N" "x < size'" using x U by auto
    show "((x,y,k) \<in> set Q.A) =
      (y \<in> U \<and> (if out then (x,y) \<in> E else (y,x) \<in> E) \<and>
        k=int(nat(if out then c x y else c y x)))"
      unfolding arc[OF less(2)] old_slice[OF less(1)]
      by (cases "y \<in> U") (simp_all add: entries[OF x])
  qed
qed

end

context seed_rows
begin

lemma seed_charge:
  assumes dist: "distinct (take count extra)" and b: "sum ((!) mass) sources \<le> b" and pos: "0 < b"
  shows "mass'!N + b + 1 \<le> 4*b"
proof -
  have "count = card sources" using distinct_card[OF dist] len by simp
  also have "\<dots> = (\<Sum>v\<in>sources. 1::nat)" by simp
  also have "\<dots> \<le> sum ((!) mass) sources"
  proof (rule sum_mono)
    fix v assume "v \<in> sources"
    then have "v<N" using spare set_take_subset[of count extra] by blast
    then show "(1::nat) \<le> mass!v" using row[of v] by arith
  qed
  also have "\<dots> \<le> b" by (rule b)
  finally show ?thesis using source_mass(1) pos by arith
qed

end

context csr_regions
begin

lemma reserved_rows:
  assumes lengths: "length mass = N" "length extra = N" "j \<le> N"
    and spare: "\<And>v. v \<in> set extra \<Longrightarrow> v < N"
  shows "seed_rows N (st out) (to out) (eid out) cst mass extra j"
  by unfold_locales (use csr degree lengths spare in auto)

theorem seeded_csr:
  assumes P: "P \<subseteq> V" and seeds: "set (take j extra) \<subseteq> P"
    and lengths: "length mass = N" "length extra = N" "j \<le> N"
    and spare: "\<And>v. v \<in> set extra \<Longrightarrow> v < N"
  shows "batch_source (Suc (Suc N)) (st out @ [length (to out)+j, length (to out)+N])
      (to out @ extra) (eid out @ replicate N (length cst)) (cst @ [0]) P
      (mass @ [Suc j,Suc N]) N D E c (set (take j extra)) out"
proof -
  interpret R: seed_rows N "st out" "to out" "eid out" cst mass extra j
    by (rule reserved_rows[OF lengths spare])
  show ?thesis by (rule R.augmented_source[OF subset_trans[OF P region] seeds])
    (rule entries; use P in auto)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms csr_regions.seeded_csr seed_rows.seed_charge})
  then () else error "Unexpected oracle in the reserved source row"
\<close>
end
