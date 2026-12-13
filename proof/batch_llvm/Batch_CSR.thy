section \<open>A temporary source for the seeded searches\<close>
theory Batch_CSR
  imports Batch_Reader_W
begin

text \<open>Give the source one zero-length arc to each surviving seed.
  No arc may return to it. We debit its row in the search budget and
  give its record zero mass in the reader. The two conventions are
  related below even when the search stops in the zero layer.\<close>

locale batch_source =
  Q: bsearch N st to eid cst "\<lambda>v. v \<in> U" mass root "int (2*D)" t +
  A: seeded_balls E c U seeds out D
  for N st to eid cst U mass root D t E c seeds out +
  assumes region: "U \<subseteq> {..<N}" and fresh: "root \<notin> U" and seeds: "seeds \<subseteq> U"
    and degrees: "\<And>v. v<N \<Longrightarrow> deg st v < mass!v"
    and first: "\<And>y k. (root,y,k) \<in> set Q.A \<longleftrightarrow> y \<in> seeds \<and> k = 0"
    and arcs: "\<And>x y k. x \<in> U \<Longrightarrow> ((x,y,k) \<in> set Q.A) =
      (y \<in> U \<and> (if out then (x,y) \<in> E else (y,x) \<in> E) \<and>
       k = int (nat (if out then c x y else c y x)))"
begin

lemma seed_view:
  assumes s: "s \<in> seeds"
  shows "queue_view N st to eid cst U mass s D (\<lambda>_ h. h) E c out"
proof -
  have su: "s \<in> U" and sn: "s < N" using seeds region s by auto
  interpret B: bsearch N st to eid cst "\<lambda>v. v \<in> U" mass s "int (2*D)" 1
    by unfold_locales (use Q.csr Q.heads sn in auto)
  show ?thesis by unfold_locales (use region su degrees arcs in auto)
qed

lemma source_front:
  assumes p: "is_arc_walk Q.A root p y"
  shows "y \<in> Set.insert root (A.ball (nat (walk_weight p)))"
proof (cases p)
  case Nil then show ?thesis using p by simp
next
  case (Cons a rest)
  obtain x s k where a: "a = (x,s,k)" by (cases a)
  have head: "x = root" "(root,s,k) \<in> set Q.A" "is_arc_walk Q.A s rest y"
    using p by (auto simp: Cons a)
  have s: "s \<in> seeds" and k: "k = 0" using head(2) first by auto
  interpret V: queue_view N st to eid cst U mass s D "\<lambda>_ h. h" E c out by (rule seed_view[OF s])
  have "y \<in> oriented_ball E c U s out (nat (walk_weight rest))"
    by (rule V.arc_walk_in_ball[OF head(3) V.source])
  then show ?thesis using s unfolding A.ball_def by (auto simp: Cons a weight_Cons k)
qed

lemma source_back:
  assumes y: "y \<in> A.ball r"
  shows "Q.\<delta> y \<le> enat r"
proof -
  obtain s where seed: "s \<in> seeds" and ball: "y \<in> oriented_ball E c U s out r"
    using y unfolding A.ball_def by auto
  interpret V: queue_view N st to eid cst U mass s D "\<lambda>_ h. h" E c out by (rule seed_view[OF seed])
  have "V.Q.\<delta> y \<le> enat r" using ball V.ball_distance[of r] by blast
  then obtain k where k: "V.Q.\<delta> y = enat k" "k \<le> r" by (cases "V.Q.\<delta> y") auto
  obtain p where p: "is_arc_walk Q.A s p y" "nat (walk_weight p) = k"
    using V.Q.\<delta>_attained[OF k(1)] by blast
  have arc: "(root,s,0) \<in> set Q.A" using first seed by simp
  have path: "is_arc_walk Q.A root ((root,s,0)#p) y" using arc p(1) by simp
  show ?thesis by (rule order_trans[OF Q.\<delta>_le[OF path]]) (simp add: weight_Cons p(2) k(2))
qed

lemma source_distance:
  "{v. v < N \<and> Q.\<delta> v \<le> enat r} = Set.insert root (A.ball r)"
proof (rule set_eqI, rule iffI)
  fix v assume v: "v \<in> {v. v < N \<and> Q.\<delta> v \<le> enat r}"
  then obtain k where k: "Q.\<delta> v = enat k" "k \<le> r" by (cases "Q.\<delta> v") auto
  obtain p where p: "is_arc_walk Q.A root p v" "nat (walk_weight p) = k" using Q.\<delta>_attained[OF k(1)] by blast
  show "v \<in> Set.insert root (A.ball r)" using source_front[OF p(1)] A.ball_mono[OF k(2)] p(2) by auto
next
  fix v assume v: "v \<in> Set.insert root (A.ball r)"
  have "is_arc_walk Q.A root [] root" by simp
  then have d: "Q.\<delta> root \<le> enat r" using Q.\<delta>_le[of "[]" root] by (simp add: walk_weight_def)
  show "v \<in> {v. v < N \<and> Q.\<delta> v \<le> enat r}"
    using v d source_back[of v r] region A.ball_sub[of r] Q.c by auto
qed

abbreviation "volume X \<equiv> sum ((!) mass) X"

lemma finite_ball: "finite (A.ball r)"
  by (rule finite_subset[OF subset_trans[OF A.ball_sub region]]) simp

lemma source_charge:
  "Q.layer_volume K = mass!root + volume (A.ball (nat K))"
  unfolding Q.layer_volume_def source_distance
  using finite_ball fresh A.ball_sub[of "nat K"] by (subst sum.insert) auto

end

subsection \<open>Exact mass thresholds for partial traces\<close>

context bsearch
begin

text \<open>The set equality behind complete_layer_volume also lets the
  reader use a different mass array from the queue.\<close>

lemma completed_records:
  assumes post: "ball_post b ps stop_at" and r: "0 \<le> r" "r \<le> cap" "\<not> inc_le stop_at r"
  shows "set (map snd (upto r ps)) = {v. v < N \<and> \<delta> v \<le> enat (nat r)}"
proof -
  let ?Q = "{v. v < N \<and> \<delta> v \<le> enat (nat r)}"
  note p = post[unfolded ball_post_def]
  have eq: "set (upto r ps) = {p \<in> set ps. fst p \<le> r}" using p by (intro sorted_upto) simp
  show "set (map snd (upto r ps)) = ?Q"
  proof
    show "set (map snd (upto r ps)) \<subseteq> ?Q"
    proof
      fix v assume "v \<in> set (map snd (upto r ps))"
      then obtain k where k: "(k,v) \<in> set ps" "k \<le> r" using eq by auto
      have "v < N" "\<delta> v = enat (nat k)" using p k by auto
      then show "v \<in> ?Q" using k(2) by simp
    qed
    show "?Q \<subseteq> set (map snd (upto r ps))"
    proof
      fix v assume v: "v \<in> ?Q"
      then obtain d where d: "\<delta> v = enat d" "int d \<le> r" using r(1) by (cases "\<delta> v") auto
      have complete: "\<forall>K. stop_at = Some K \<longrightarrow> int d < K" using d(2) r(3) by (auto simp: inc_le_def)
      have dcap: "int d \<le> cap" using d r by linarith
      have reached: "\<forall>x<N. \<forall>d. \<delta> x = enat d \<longrightarrow> int d \<le> cap \<longrightarrow>
        (\<forall>K. stop_at = Some K \<longrightarrow> int d < K) \<longrightarrow> x \<in> image snd (set ps)" using p by (elim conjE) assumption
      have vN: "v < N" using v by simp
      have "v \<in> image snd (set ps)" using reached[rule_format, OF vN d(1) dcap complete[rule_format]] .
      then obtain k where k: "(k,v) \<in> set ps" by force
      have "0 \<le> k" "\<delta> v = enat (nat k)" using p k by auto
      then have "k = int d" using d(1) by simp
      then show "v \<in> set (map snd (upto r ps))" using k d(2) eq by force
    qed
  qed
qed

end

context batch_source
begin

lemma complete_iff_budget:
  assumes post: "Q.ball_post (mass!root + b) ps stop_at"
    and stop: "\<forall>K. stop_at = Some K \<longrightarrow> mass!root + b < Q.layer_volume K"
    and r: "r \<le> 2*D"
  shows "\<not> inc_le stop_at (int r) \<longleftrightarrow> volume (A.ball r) \<le> b"
proof
  assume ok: "\<not> inc_le stop_at (int r)"
  have total: "vol_pts mass ps \<le> mass!root+b" using post unfolding Q.ball_post_def vol_pts_def by blast
  have "mass!root + volume (A.ball r) = Q.layer_volume (int r)" by (simp only: source_charge nat_int)
  also have "\<dots> = vol_pts mass (upto (int r) ps)" by (rule Q.complete_layer_volume[OF post _ _ ok, symmetric]) (use r in simp_all)
  also have "\<dots> \<le> mass!root+b" by (rule order_trans[OF vol_upto_le total])
  finally show "volume (A.ball r) \<le> b" by simp
next
  assume fits: "volume (A.ball r) \<le> b"
  show "\<not> inc_le stop_at (int r)"
  proof
    assume "inc_le stop_at (int r)"
    then obtain K where K: "stop_at = Some K" "K \<le> int r" unfolding inc_le_def by blast
    have "b < volume (A.ball (nat K))" using stop[rule_format, OF K(1)] by (simp only: source_charge add_less_cancel_left)
    also have "\<dots> \<le> volume (A.ball r)" by (rule sum_mono2[OF finite_ball A.ball_mono]) (use K(2) in simp_all)
    finally show False using fits by arith
  qed
qed

lemma read_complete:
  assumes post: "Q.ball_post b ps stop_at"
    and r: "r \<le> 2*D" and ok: "\<not> inc_le stop_at (int r)"
    and read: "reader_mass!root = 0" "\<And>v. v \<in> U \<Longrightarrow> reader_mass!v = mass!v"
  shows "prefix_ball ps r = Set.insert root (A.ball r)"
    "prefix_weight reader_mass ps r = volume (A.ball r)"
proof -
  have recs: "set (map snd (upto (int r) ps)) = Set.insert root (A.ball r)"
    using Q.completed_records[OF post _ _ ok] r by (simp add: source_distance)
  then show "prefix_ball ps r = Set.insert root (A.ball r)" by (simp only: prefix_ball_def)
  have dis: "distinct (map snd ps)" using post unfolding Q.ball_post_def by blast
  have "prefix_weight reader_mass ps r = sum ((!) reader_mass) (Set.insert root (A.ball r))"
    unfolding prefix_weight_def by (rule complete_prefix_count(2)[OF dis recs])
  also have "\<dots> = sum ((!) reader_mass) (A.ball r)" using read(1) fresh A.ball_sub[of r]
    by (subst sum.insert[OF finite_ball]) auto
  also have "\<dots> = volume (A.ball r)" by (rule sum.cong[OF refl]) (use A.ball_sub[of r] read(2) in auto)
  finally show "prefix_weight reader_mass ps r = volume (A.ball r)" .
qed

end

subsection \<open>Reusing a reserved row in both graph directions\<close>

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
subsection \<open>Changing the temporary source in place\<close>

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
