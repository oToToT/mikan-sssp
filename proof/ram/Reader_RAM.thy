section \<open>Reading a search for the block test, step by step\<close>
theory Reader_RAM
  imports Read_RAM
begin

lemma light_block_cut:
  fixes s :: "nat \<Rightarrow> nat"
  assumes mono: "\<And>i j. i \<le> j \<Longrightarrow> s i \<le> s j" and light: "dy_block L T G s k"
    and i: "4*G*k+G \<le> i" "i < 4*G*k+3*G"
  shows "band_cut_test L T G s i \<longleftrightarrow> dy_shell L T s i"
proof -
  let ?a = "s (4*G*k)" and ?b = "s (4*G*Suc k)"
  have lo: "4*G*k \<le> i-G" using i(1) by arith
  have hi: "i+G \<le> 4*G*Suc k" using i(2) by simp
  have w1: "s (i+G) - s (i-G) \<le> ?b - s (i-G)" by (rule diff_le_mono[OF mono[OF hi]])
  have w2: "?b - s (i-G) \<le> ?b - ?a" by (rule diff_le_mono2[OF mono[OF lo]])
  have grow: "?b - ?a \<le> ?a * (deficit T ?b * G) div (12*L)" using light unfolding dy_block_def .
  have ai: "?a \<le> s i" by (rule mono) (use i(1) in arith)
  have ib: "s i \<le> ?b" by (rule mono) (use i(2) in simp)
  have "?a * (deficit T ?b * G) div (12*L) \<le> s i * (deficit T (s i) * G) div (12*L)"
  proof (cases "s i = 0")
    case True
    then show ?thesis using ai by simp
  next
    case False
    have "deficit T ?b \<le> deficit T (s i)" by (rule deficit_antimono) (use False ib in simp_all)
    then show ?thesis by (intro div_le_mono mult_le_mono ai mult_le_mono1)
  qed
  then have "s (i+G) - s (i-G) \<le> s i * (deficit T (s i) * G) div (12*L)" using w1 w2 grow by linarith
  then show ?thesis unfolding band_cut_test_def by blast
qed

instantiation band_choice :: mag begin
fun mag_band_choice :: "band_choice \<Rightarrow> nat" where
  "mag_band_choice (Heavy_Block k) = k"
| "mag_band_choice (Light_Cut k i) = max k i"
instance ..
end

text \<open>The reader \<open>read_band\<close> evaluated on the records of a search. A cursor walks the records,
  which are sorted by distance, and keeps the number and the mass of those within the current
  radius. A first pass reads block ends until a block is heavy or light, a second pass reads
  the shells of a light block until one is thin, and four more walks find where the three
  sets of a light answer end. A test that fails shows growth, so it passes a new record:
  each pass makes at most one test more than there are records, whatever the number of
  blocks and shells. The reader takes \<open>O(q + 1)\<close> steps on \<open>q\<close> records.

  The deficit \<open>bits (T div x) - 1\<close> is read from a table of bit lengths up to \<open>T\<close>, built once
  per correction. The answer of a light side names its three sets by positions in the
  records: \<open>A\<close> and \<open>B\<close> are prefixes and the band is a slice (\<open>rabs\<close>).\<close>

definition cnt :: "helem list \<Rightarrow> nat \<Rightarrow> nat" where "cnt ps r = length (upto (int r) ps)"

lemma upto_cnt: "upto (int r) ps = take (cnt ps r) ps"
  unfolding cnt_def upto_def by (rule takeWhile_eq_take)

lemma prefix_weight_cnt: "prefix_weight mass ps r = vol_pts mass (take (cnt ps r) ps)"
  by (simp add: prefix_weight_def upto_cnt)

lemma prefix_ball_cnt: "prefix_ball ps r = set (map snd (take (cnt ps r) ps))"
  by (simp add: prefix_ball_def upto_cnt)

lemma cnt_le: "cnt ps r \<le> length ps"
  unfolding cnt_def upto_def by (rule length_takeWhile_le)

lemma cnt_below:
  assumes "i < cnt ps r" shows "fst (ps ! i) \<le> int r"
proof -
  have l: "i < length (take (cnt ps r) ps)" using assms cnt_le[of ps r] by simp
  have "take (cnt ps r) ps ! i \<in> set (upto (int r) ps)" unfolding upto_cnt by (rule nth_mem[OF l])
  then have "ps ! i \<in> set (takeWhile (\<lambda>(k, x). k \<le> int r) ps)" using assms by (simp add: upto_def)
  then show ?thesis by (auto dest: set_takeWhileD simp: case_prod_unfold)
qed

lemma cnt_mono:
  assumes "r \<le> r'" shows "cnt ps r \<le> cnt ps r'"
proof -
  have all: "(\<lambda>(k, x). k \<le> int r') (ps ! i)" if "i < cnt ps r" for i
    using cnt_below[OF that] assms by (simp add: case_prod_unfold)
  show ?thesis using length_takeWhile_less_P_nth[where P = "\<lambda>(k, x). k \<le> int r'" and xs = ps and j = "cnt ps r", OF all cnt_le]
    by (simp add: cnt_def upto_def)
qed

lemma cnt_stop:
  assumes "\<forall>i<p. fst (ps ! i) \<le> int r" "p \<le> length ps" "p < length ps \<longrightarrow> \<not> fst (ps ! p) \<le> int r"
  shows "cnt ps r = p"
proof -
  have "takeWhile (\<lambda>(k, x). k \<le> int r) ps = take p ps"
    by (rule takeWhile_eq_take_P_nth) (use assms in \<open>auto simp: case_prod_unfold\<close>)
  then show ?thesis using assms(2) by (simp add: cnt_def upto_def)
qed

lemma vol_take_Suc:
  "p < length ps \<Longrightarrow> vol_pts mass (take (Suc p) ps) = vol_pts mass (take p ps) + mass ! snd (ps ! p)"
  by (simp add: vol_pts_def take_Suc_conv_app_nth case_prod_unfold)

lemma weight_grows_count:
  assumes "cnt ps r = cnt ps r'" shows "prefix_weight mass ps r = prefix_weight mass ps r'"
  using assms by (simp add: prefix_weight_cnt)

subsection \<open>The cursor\<close>

text \<open>Advance a cursor \<open>(p, s)\<close>, at position \<open>p\<close> with the mass \<open>s\<close> of the records before it,
  past every record within radius \<open>r\<close>: three steps per record and three per test.\<close>

definition adv :: "nat list \<Rightarrow> helem list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> (nat \<times> nat) tick" where
  "adv mass ps r = twhile 3 (\<lambda>(p, s). p < length ps \<and> fst (ps ! p) \<le> int r)
     (\<lambda>(p, s). step 3 (Suc p, s + mass ! snd (ps ! p)))"

lemma adv_spec:
  assumes p0: "p0 \<le> cnt ps r" and s0: "s0 = vol_pts mass (take p0 ps)"
  shows "tval (adv mass ps r (p0, s0)) = (cnt ps r, prefix_weight mass ps r)"
    "ttime (adv mass ps r (p0, s0)) \<le> 6 * (cnt ps r - p0) + 3"
proof -
  let ?b = "\<lambda>(p, s). p < length ps \<and> fst (ps ! p) \<le> int r"
  let ?f = "\<lambda>(p, s). step 3 (Suc p, s + mass ! snd (ps ! p))"
  define P where "P = (\<lambda>(p, s). p \<le> cnt ps r \<and> s = vol_pts mass (take p ps))"
  define \<Phi> where "\<Phi> = (\<lambda>(p::nat, s::nat). 6 * (int (cnt ps r) - int p))"
  have body: "P (tval (?f x)) \<and> (\<lambda>(p, s). length ps - p) (tval (?f x)) < (\<lambda>(p, s). length ps - p) x \<and>
      int (ttime (?f x)) + int 3 + \<Phi> (tval (?f x)) \<le> \<Phi> x" if "P x" "?b x" for x
  proof -
    obtain p s where x: "x = (p, s)" by (cases x)
    have p: "p < length ps" "fst (ps ! p) \<le> int r" "p \<le> cnt ps r" "s = vol_pts mass (take p ps)"
      using that by (simp_all add: x P_def)
    have all: "(\<lambda>(k, x). k \<le> int r) (ps ! i)" if "i < Suc p" for i
    proof (cases "i < p")
      case True then show ?thesis using cnt_below[of i ps r] p(3) by (simp add: case_prod_unfold)
    next
      case False then have "i = p" using that by simp
      then show ?thesis using p(2) by (simp add: case_prod_unfold)
    qed
    have lt: "Suc p \<le> cnt ps r"
      using length_takeWhile_less_P_nth[where P = "\<lambda>(k, x). k \<le> int r" and xs = ps and j = "Suc p", OF all Suc_leI[OF p(1)]]
      by (simp add: cnt_def upto_def)
    show ?thesis using p lt by (simp add: x P_def \<Phi>_def vol_take_Suc)
  qed
  note W = twhile_rule[where P = P and b = ?b and f = ?f and \<mu> = "\<lambda>(p, s). length ps - p" and c = 3
      and \<Phi> = \<Phi>, OF _ body]
  have P0: "P (p0, s0)" using p0 s0 by (simp add: P_def)
  obtain p s where e: "tval (adv mass ps r (p0, s0)) = (p, s)" by (metis prod.exhaust)
  have Pe: "P (p, s)" and stop: "\<not> ?b (p, s)" using W(1,2)[OF P0] e by (simp_all add: adv_def)
  have below: "\<forall>i<p. fst (ps ! i) \<le> int r" using Pe cnt_below by (auto simp: P_def)
  have pl: "p \<le> length ps" using Pe cnt_le[of ps r] by (simp add: P_def)
  have cp: "cnt ps r = p" by (rule cnt_stop[OF below pl]) (use stop in simp)
  show "tval (adv mass ps r (p0, s0)) = (cnt ps r, prefix_weight mass ps r)"
    using e Pe cp by (simp add: P_def prefix_weight_cnt)
  have "int (ttime (adv mass ps r (p0, s0))) + \<Phi> (p, s) \<le> \<Phi> (p0, s0) + 3"
    using W(3)[OF P0] e by (simp add: adv_def)
  then show "ttime (adv mass ps r (p0, s0)) \<le> 6 * (cnt ps r - p0) + 3" using cp p0 by (simp add: \<Phi>_def)
qed

lemma adv0:
  "tval (adv mass ps r (0, 0)) = (cnt ps r, prefix_weight mass ps r)" "ttime (adv mass ps r (0, 0)) \<le> 6 * cnt ps r + 3"
  using adv_spec[of 0 ps r 0 mass] by (simp_all add: vol_pts_def)

lemma vol_take_le: "vol_pts mass (take p ps) \<le> vol_pts mass ps"
proof -
  have "vol_pts mass ps = vol_pts mass (take p ps) + vol_pts mass (drop p ps)"
    unfolding vol_pts_def by (metis append_take_drop_id map_append sum_list_append)
  then show ?thesis by simp
qed

lemma pw_le: "prefix_weight mass ps r \<le> vol_pts mass ps"
  using prefix_weight_cnt[of mass ps r] vol_take_le[of mass _ ps] by simp

text \<open>A cursor stores positions in the list and masses of its prefixes.\<close>

lemma adv_mag:
  assumes p0: "p0 \<le> cnt ps r" and s0: "s0 = vol_pts mass (take p0 ps)" and B: "length ps \<le> B" "vol_pts mass ps \<le> B"
  shows "tmag (adv mass ps r (p0, s0)) \<le> B"
proof -
  let ?b = "\<lambda>(p, s). p < length ps \<and> fst (ps ! p) \<le> int r"
  let ?f = "\<lambda>(p, s). step 3 (Suc p, s + mass ! snd (ps ! p))"
  define P where "P = (\<lambda>(p, s). s = vol_pts mass (take p ps))"
  have body: "P (tval (?f x)) \<and> (\<lambda>(p, s). length ps - p) (tval (?f x)) < (\<lambda>(p, s). length ps - p) x \<and> tmag (?f x) \<le> B"
    if "P x" "?b x" for x
  proof -
    obtain p s where x: "x = (p, s)" by (cases x)
    have p: "p < length ps" "s = vol_pts mass (take p ps)" using that by (simp_all add: x P_def)
    have v: "s + mass ! snd (ps ! p) = vol_pts mass (take (Suc p) ps)" using p by (simp add: vol_take_Suc)
    show ?thesis using p v vol_take_le[of mass "Suc p" ps] B by (simp add: x P_def)
  qed
  have "tmag (twhile 3 ?b ?f (p0, s0)) \<le> B"
    by (rule twhile_mag(2)[where P = P and \<mu> = "\<lambda>(p, s). length ps - p", OF _ body]) (simp_all add: P_def s0)
  then show ?thesis by (simp add: adv_def)
qed

lemma adv_out:
  "fst (tval (adv mass ps r (0, 0))) \<le> length ps" "snd (tval (adv mass ps r (0, 0))) \<le> vol_pts mass ps"
  using adv0(1)[of mass ps r] cnt_le[of ps r] prefix_weight_cnt[of mass ps r] vol_take_le[of mass _ ps] by simp_all

lemma adv0_mag: "length ps \<le> B \<Longrightarrow> vol_pts mass ps \<le> B \<Longrightarrow> tmag (adv mass ps r (0, 0)) \<le> B"
  by (rule adv_mag) (simp_all add: vol_pts_def)

lemma bits_le_self: "bits x \<le> x"
proof (induction x rule: less_induct)
  case (less x)
  show ?case
  proof (cases "x = 0")
    case False
    then have "bits (x div 2) \<le> x div 2" using less by simp
    then show ?thesis using False bits_pos[of x] by simp
  qed simp
qed

lemma find_upt_first:
  assumes "a \<le> k" "k < b" "P k" "\<forall>j. a \<le> j \<longrightarrow> j < k \<longrightarrow> \<not> P j"
  shows "List.find P [a..<b] = Some k"
  unfolding find_Some_iff using assms by (intro exI[of _ "k - a"]) (auto simp: nth_upt less_diff_conv2)

lemma find_upt_none:
  assumes "\<forall>j. a \<le> j \<longrightarrow> j < b \<longrightarrow> \<not> P j" shows "List.find P [a..<b] = None"
  unfolding find_None_iff using assms by auto

subsection \<open>The two passes\<close>

definition dtab :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "dtab btab T x = btab ! (T div x) - 1"

datatype rside = RMore | RHeavy | RLight nat nat nat nat

instantiation rside :: mag begin
fun mag_rside :: "rside \<Rightarrow> nat" where
  "mag_rside RMore = 0"
| "mag_rside RHeavy = 0"
| "mag_rside (RLight a b c1 c2) = max (max a b) (max c1 c2)"
instance ..
end

definition rabs :: "helem list \<Rightarrow> rside \<Rightarrow> nat band_side" where
  "rabs ps z = (case z of RMore \<Rightarrow> Side_More | RHeavy \<Rightarrow> Side_Heavy
     | RLight a b c1 c2 \<Rightarrow> Side_Light (set (map snd (take a ps))) (set (map snd (take b ps)))
         (set (map snd (take c2 ps)) - set (map snd (take c1 ps))))"

locale rreader =
  fixes mass :: "nat list" and ps :: "helem list" and btab :: "nat list" and L T G n D S w :: nat
  assumes btab: "\<And>x. x \<le> T \<Longrightarrow> btab ! x = bits x"
begin

abbreviation "rad i \<equiv> D * i div S"
abbreviation "wt i \<equiv> prefix_weight mass ps (rad i)"
abbreviation "ct i \<equiv> cnt ps (rad i)"
abbreviation "q \<equiv> length ps"
text \<open>The block pass has two parameters for mass. The deficit always
  uses the region mass T. The extra parameter H sets the early exit at
  the ceiling of H/8. A band search takes H = T. A scan of an already
  light list can put that exit beyond its total mass.\<close>

abbreviation "bf H k \<equiv> (H+7) div 8 \<le> wt (4*G*Suc k) \<or> dy_block L T G wt k"

lemma rad_mono: "i \<le> j \<Longrightarrow> rad i \<le> rad j" by (intro div_le_mono mult_le_mono2)
lemma ct_mono: "i \<le> j \<Longrightarrow> ct i \<le> ct j" by (rule cnt_mono[OF rad_mono])
lemma wt_mono: "i \<le> j \<Longrightarrow> wt i \<le> wt j" by (rule prefix_weight_mono[OF rad_mono])

lemma grow_ct:
  assumes "wt i < wt j" "i \<le> j" shows "ct i < ct j"
proof -
  have "ct i \<noteq> ct j" using weight_grows_count[of ps "rad i" "rad j" mass] assms(1) by auto
  then show ?thesis using ct_mono[OF assms(2)] by simp
qed

lemma deficit_tab: "dtab btab T x = deficit T x"
  using btab[of "T div x"] by (simp add: deficit_def dtab_def)

lemma at_ct: "wt i = vol_pts mass (take (ct i) ps)" by (rule prefix_weight_cnt)

text \<open>The block pass. A state is the next block, the cursor at its start, and the answer once
  found together with the cursor and the weight at the end of that block.\<close>

definition bbody :: "nat \<Rightarrow> nat \<times> nat \<times> nat \<times> (nat \<times> nat) option \<Rightarrow> (nat \<times> nat \<times> nat \<times> (nat \<times> nat) option) tick" where
  "bbody H x = (case x of (k, p, s, res) \<Rightarrow> do {
     rr \<leftarrow> step 6 (D * (4*G*Suc k) div S);
     c \<leftarrow> adv mass ps rr (p, s);
     df \<leftarrow> step 4 (dtab btab T (snd c));
     hit \<leftarrow> step 12 ((H+7) div 8 \<le> snd c \<or> snd c - s \<le> s * (df * G) div (12*L));
     if hit then step 1 (k, fst c, snd c, Some (k, snd c)) else step 1 (Suc k, fst c, snd c, None) })"

definition bpass :: "nat \<Rightarrow> nat \<times> nat \<times> nat \<times> (nat \<times> nat) option \<Rightarrow> (nat \<times> nat \<times> nat \<times> (nat \<times> nat) option) tick" where
  "bpass H = twhile 3 (\<lambda>(k, p, s, res). res = None \<and> k < n) (bbody H)"

definition BI :: "nat \<Rightarrow> nat \<times> nat \<times> nat \<times> (nat \<times> nat) option \<Rightarrow> bool" where
  "BI H x = (case x of (k, p, s, res) \<Rightarrow> p \<le> q \<and> (\<forall>j<k. \<not> bf H j) \<and>
     (res = None \<longrightarrow> k \<le> n \<and> p = ct (4*G*k) \<and> s = wt (4*G*k)) \<and>
     (\<forall>j s1. res = Some (j, s1) \<longrightarrow> j = k \<and> k < n \<and> bf H k \<and> s1 = wt (4*G*Suc k)))"

definition bphi :: "nat \<times> nat \<times> nat \<times> (nat \<times> nat) option \<Rightarrow> int" where
  "bphi x = (case x of (k, p, s, res) \<Rightarrow>
    40 * (int q - int p) + (if res = None then 40 else 0))"

lemma bpass_body:
  assumes I: "BI H x" and live: "(\<lambda>(k, p, s, res). res = None \<and> k < n) x"
  shows "BI H (tval (bbody H x)) \<and> (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody H x))
      < (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x \<and>
      int (ttime (bbody H x)) + int 3 + bphi (tval (bbody H x)) \<le> bphi x"
proof -
  obtain k p s res where x: "x = (k, p, s, res)" by (cases x)
  have r: "res = None" "k < n" using live by (simp_all add: x)
  have pk: "p = ct (4*G*k)" "s = wt (4*G*k)" "\<forall>j<k. \<not> bf H j" using I r by (simp_all add: x BI_def)
  let ?r = "D * (4*G*Suc k) div S"
  have pc: "p \<le> cnt ps ?r" using pk(1) ct_mono[of "4*G*k" "4*G*Suc k"] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk(1,2) at_ct by simp
  note A = adv_spec[OF pc sc]
  have c: "tval (adv mass ps ?r (p, s)) = (ct (4*G*Suc k), wt (4*G*Suc k))" using A(1) by simp
  let ?hit = "(H+7) div 8 \<le> wt (4*G*Suc k) \<or> wt (4*G*Suc k) - s \<le> s * (deficit T (wt (4*G*Suc k)) * G) div (12*L)"
  have hit_bf: "?hit \<longleftrightarrow> bf H k" using pk(2) by (simp add: dy_block_def)
  have tm: "ttime (bbody H x) = 23 + ttime (adv mass ps ?r (p, s))"
    by (simp add: bbody_def x c deficit_tab del: mult_Suc_right)
  have tmb: "ttime (adv mass ps ?r (p, s)) \<le> 6 * (ct (4*G*Suc k) - p) + 3" using A(2) by simp
  have ql: "ct (4*G*Suc k) \<le> q" by (rule cnt_le)
  have t1: "int (ttime (bbody H x)) = 23 + int (ttime (adv mass ps ?r (p, s)))" using tm by simp
  have t2: "int (ttime (adv mass ps ?r (p, s))) \<le> 6 * int (ct (4*G*Suc k)) - 6 * int p + 3"
    using tmb pc by (simp add: of_nat_diff)
  have P0: "bphi x = 40 * int q - 40 * int p + 40" by (simp add: x bphi_def r(1))
  have i3: "int (3::nat) = 3" by simp
  show ?thesis
  proof (cases "bf H k")
    case True
    have v: "tval (bbody H x) = (k, ct (4*G*Suc k), wt (4*G*Suc k), Some (k, wt (4*G*Suc k)))"
      using True hit_bf by (simp add: bbody_def x c deficit_tab del: mult_Suc_right)
    have "BI H (tval (bbody H x))" unfolding v BI_def using pk(3) r(2) True ql by simp
    moreover have "int (ttime (bbody H x)) + int 3 + bphi (tval (bbody H x)) \<le> bphi x"
    proof -
      have "bphi (tval (bbody H x)) = 40 * int q - 40 * int (ct (4*G*Suc k))" by (simp add: v bphi_def)
      then show ?thesis using t1 t2 P0 pc i3 by linarith
    qed
    moreover have "(\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody H x)) = n - k"
      by (simp add: v)
    moreover have "(\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x = n - k + 1"
      by (simp add: x r(1))
    ultimately show ?thesis by simp
  next
    case False
    have v: "tval (bbody H x) = (Suc k, ct (4*G*Suc k), wt (4*G*Suc k), None)"
      using False hit_bf by (simp add: bbody_def x c deficit_tab del: mult_Suc_right)
    have grow: "wt (4*G*k) < wt (4*G*Suc k)" using False pk(2) by (simp add: dy_block_def) linarith
    have adv1: "p < ct (4*G*Suc k)" using grow_ct[OF grow] pk(1) by simp
    have "BI H (tval (bbody H x))" unfolding v BI_def using pk(3) r(2) False ql by (simp add: less_Suc_eq)
    moreover have "int (ttime (bbody H x)) + int 3 + bphi (tval (bbody H x)) \<le> bphi x"
    proof -
      have "bphi (tval (bbody H x)) = 40 * int q - 40 * int (ct (4*G*Suc k)) + 40" by (simp add: v bphi_def)
      then show ?thesis using t1 t2 P0 adv1 i3 by linarith
    qed
    moreover have "(\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody H x)) = n - Suc k + 1"
      by (simp add: v)
    moreover have "(\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x = n - k + 1"
      by (simp add: x r(1))
    ultimately show ?thesis using r(2) by simp
  qed
qed

lemma bpass_spec:
  defines "x0 \<equiv> (0, ct 0, wt 0, None)"
  shows "(case snd (snd (snd (tval (bpass H x0)))) of None \<Rightarrow> List.find (\<lambda>k. bf H k) [0..<n] = None
      | Some (k, s1) \<Rightarrow> List.find (\<lambda>k. bf H k) [0..<n] = Some k \<and> s1 = wt (4*G*Suc k))"
    "ttime (bpass H x0) \<le> 40 * q + 43"
proof -
  define \<Phi> where "\<Phi> = bphi"
  let ?b = "\<lambda>(k, p, s, res). res = None \<and> k < n"
  have body: "BI H (tval (bbody H x)) \<and> (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody H x))
      < (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x \<and>
      int (ttime (bbody H x)) + int 3 + \<Phi> (tval (bbody H x)) \<le> \<Phi> x" if I: "BI H x" and live: "?b x" for x
    unfolding \<Phi>_def by (rule bpass_body[OF that])
  have I0: "BI H x0" by (simp add: x0_def BI_def cnt_le)
  note W = twhile_rule[where P = "BI H" and b = ?b and f = "bbody H"
      and \<mu> = "\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)" and c = 3 and \<Phi> = \<Phi>, OF I0 body]
  obtain k p s res where e: "tval (bpass H x0) = (k, p, s, res)" by (metis prod.exhaust)
  have Ie: "BI H (k, p, s, res)" and stop: "\<not> (res = None \<and> k < n)" using W(1,2) e by (simp_all add: bpass_def)
  show "(case snd (snd (snd (tval (bpass H x0)))) of None \<Rightarrow> List.find (\<lambda>k. bf H k) [0..<n] = None
      | Some (k, s1) \<Rightarrow> List.find (\<lambda>k. bf H k) [0..<n] = Some k \<and> s1 = wt (4*G*Suc k))"
  proof (cases res)
    case None
    then have "k = n" "\<forall>j<k. \<not> bf H j" using Ie stop by (simp_all add: BI_def)
    then show ?thesis using e None by (simp add: find_upt_none)
  next
    case (Some js)
    obtain j s1 where js: "js = (j, s1)" by (cases js)
    have "j = k" "k < n" "bf H k" "s1 = wt (4*G*Suc k)" "\<forall>i<k. \<not> bf H i" using Ie Some js by (simp_all add: BI_def)
    then show ?thesis using e Some js by (simp add: find_upt_first)
  qed
  have "int (ttime (bpass H x0)) + \<Phi> (tval (bpass H x0)) \<le> \<Phi> x0 + 3" using W(3) by (simp add: bpass_def)
  moreover have "0 \<le> \<Phi> (tval (bpass H x0))" using Ie e by (simp add: \<Phi>_def bphi_def BI_def)
  moreover have "\<Phi> x0 \<le> 40 * int q + 40" by (simp add: \<Phi>_def bphi_def x0_def)
  ultimately show "ttime (bpass H x0) \<le> 40 * q + 43" by linarith
qed

text \<open>The shell pass inside a light block: the next shell, the cursor at it, and the thin shell
  once found.\<close>

definition sbody :: "nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> (nat \<times> nat \<times> nat \<times> nat option) tick" where
  "sbody x = (case x of (i, p, s, res) \<Rightarrow> do {
     rr \<leftarrow> step 6 (D * Suc i div S);
     c \<leftarrow> adv mass ps rr (p, s);
     df \<leftarrow> step 4 (dtab btab T s);
     hit \<leftarrow> step 8 (snd c - s \<le> s * df div (24*L));
     if hit then step 1 (i, fst c, snd c, Some i) else step 1 (Suc i, fst c, snd c, None) })"

definition spass :: "nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> (nat \<times> nat \<times> nat \<times> nat option) tick" where
  "spass e = twhile 3 (\<lambda>(i, p, s, res). res = None \<and> i < e) sbody"

definition SI :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> bool" where
  "SI a e x = (case x of (i, p, s, res) \<Rightarrow> p \<le> q \<and> a \<le> i \<and> (\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> dy_shell L T wt j) \<and>
     (res = None \<longrightarrow> i \<le> e \<and> p = ct i \<and> s = wt i) \<and>
     (\<forall>j. res = Some j \<longrightarrow> j = i \<and> i < e \<and> dy_shell L T wt i))"

definition sphi :: "nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> int" where
  "sphi x = (case x of (i, p, s, res) \<Rightarrow> 40 * int q - 40 * int p + (if res = None then 40 else 0))"

definition smu :: "nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> nat" where
  "smu e x = (case x of (i, p, s, res) \<Rightarrow> (e - i) + (if res = None then 1 else 0))"

lemma spass_body:
  assumes I: "SI a e x" and live: "(\<lambda>(i, p, s, res). res = None \<and> i < e) x"
  shows "SI a e (tval (sbody x)) \<and> smu e (tval (sbody x)) < smu e x \<and>
      int (ttime (sbody x)) + int 3 + sphi (tval (sbody x)) \<le> sphi x"
proof -
  obtain i p s res where x: "x = (i, p, s, res)" by (cases x)
  have r: "res = None" "i < e" using live by (simp_all add: x)
  have pk: "p = ct i" "s = wt i" "a \<le> i" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> dy_shell L T wt j"
    using I r by (simp_all add: x SI_def)
  let ?r = "D * Suc i div S"
  have pc: "p \<le> cnt ps ?r" using pk(1) ct_mono[of i "Suc i"] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk(1,2) at_ct by simp
  note A = adv_spec[OF pc sc]
  have c: "tval (adv mass ps ?r (p, s)) = (ct (Suc i), wt (Suc i))" using A(1) by simp
  have hit_sh: "(wt (Suc i) - s \<le> s * deficit T s div (24*L)) \<longleftrightarrow> dy_shell L T wt i"
    using pk(2) by (simp add: dy_shell_def)
  have tm: "ttime (sbody x) = 19 + ttime (adv mass ps ?r (p, s))"
    by (simp add: sbody_def x c deficit_tab del: mult_Suc_right)
  have tmb: "ttime (adv mass ps ?r (p, s)) \<le> 6 * (ct (Suc i) - p) + 3" using A(2) by simp
  have ql: "ct (Suc i) \<le> q" by (rule cnt_le)
  have t1: "int (ttime (sbody x)) = 19 + int (ttime (adv mass ps ?r (p, s)))" using tm by simp
  have t2: "int (ttime (adv mass ps ?r (p, s))) \<le> 6 * int (ct (Suc i)) - 6 * int p + 3"
    using tmb pc by (simp add: of_nat_diff)
  have P0: "sphi x = 40 * int q - 40 * int p + 40" by (simp add: x sphi_def r(1))
  have M0: "smu e x = e - i + 1" by (simp add: x smu_def r(1))
  have i3: "int (3::nat) = 3" by simp
  show ?thesis
  proof (cases "dy_shell L T wt i")
    case True
    have v: "tval (sbody x) = (i, ct (Suc i), wt (Suc i), Some i)"
      using True hit_sh by (simp add: sbody_def x c deficit_tab del: mult_Suc_right)
    have "SI a e (tval (sbody x))" unfolding v SI_def using pk(3,4) r(2) True ql by simp
    moreover have "sphi (tval (sbody x)) = 40 * int q - 40 * int (ct (Suc i))" by (simp add: v sphi_def)
    then have "int (ttime (sbody x)) + int 3 + sphi (tval (sbody x)) \<le> sphi x" using t1 t2 P0 pc i3 by linarith
    moreover have "smu e (tval (sbody x)) = e - i" by (simp add: v smu_def)
    ultimately show ?thesis using M0 by simp
  next
    case False
    have v: "tval (sbody x) = (Suc i, ct (Suc i), wt (Suc i), None)"
      using False hit_sh by (simp add: sbody_def x c deficit_tab del: mult_Suc_right)
    have grow: "wt i < wt (Suc i)" using False pk(2) by (simp add: dy_shell_def)
    have adv1: "p < ct (Suc i)" using grow_ct[OF grow] pk(1) by simp
    have "SI a e (tval (sbody x))" unfolding v SI_def using pk(3,4) r(2) False ql
      by (simp add: less_Suc_eq)
    moreover have "sphi (tval (sbody x)) = 40 * int q - 40 * int (ct (Suc i)) + 40" by (simp add: v sphi_def)
    then have "int (ttime (sbody x)) + int 3 + sphi (tval (sbody x)) \<le> sphi x" using t1 t2 P0 adv1 i3 by linarith
    moreover have "smu e (tval (sbody x)) = e - Suc i + 1" by (simp add: v smu_def)
    ultimately show ?thesis using M0 r(2) by simp
  qed
qed

lemma spass_spec:
  assumes ae: "a \<le> e"
  defines "x0 \<equiv> (a, ct a, wt a, None)"
  shows "snd (snd (snd (tval (spass e x0)))) = List.find (dy_shell L T wt) [a..<e]"
    "ttime (spass e x0) \<le> 40 * q + 43"
proof -
  define \<Phi> where "\<Phi> = sphi"
  define \<mu> where "\<mu> = smu e"
  let ?b = "\<lambda>(i, p, s, res). res = None \<and> i < e"
  have body: "SI a e (tval (sbody x)) \<and> \<mu> (tval (sbody x)) < \<mu> x \<and>
      int (ttime (sbody x)) + int 3 + \<Phi> (tval (sbody x)) \<le> \<Phi> x" if I: "SI a e x" and live: "?b x" for x
    unfolding \<Phi>_def \<mu>_def by (rule spass_body[OF that])
  have I0: "SI a e x0" using ae by (simp add: x0_def SI_def cnt_le)
  note W = twhile_rule[where P = "SI a e" and b = ?b and f = sbody and \<mu> = \<mu> and c = 3 and \<Phi> = \<Phi>, OF I0 body]
  obtain i p s res where ex: "tval (spass e x0) = (i, p, s, res)" by (metis prod.exhaust)
  have Ie: "SI a e (i, p, s, res)" and stop: "\<not> (res = None \<and> i < e)" using W(1,2) ex by (simp_all add: spass_def)
  show "snd (snd (snd (tval (spass e x0)))) = List.find (dy_shell L T wt) [a..<e]"
  proof (cases res)
    case None
    then have "i = e" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> dy_shell L T wt j" using Ie stop by (simp_all add: SI_def)
    then show ?thesis using ex None by (simp add: find_upt_none)
  next
    case (Some j)
    have "j = i" "a \<le> i" "i < e" "dy_shell L T wt i" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> dy_shell L T wt j"
      using Ie Some by (simp_all add: SI_def)
    then show ?thesis using ex Some by (simp add: find_upt_first)
  qed
  have "int (ttime (spass e x0)) + \<Phi> (tval (spass e x0)) \<le> \<Phi> x0 + 3" using W(3) by (simp add: spass_def)
  moreover have "0 \<le> \<Phi> (tval (spass e x0))" using Ie ex by (simp add: \<Phi>_def sphi_def SI_def)
  moreover have "\<Phi> x0 \<le> 40 * int q + 40" by (simp add: \<Phi>_def sphi_def x0_def)
  ultimately show "ttime (spass e x0) \<le> 40 * q + 43" by linarith
qed

subsection \<open>The block choice and the answer\<close>

definition guarded_choice where
  "guarded_choice H = Option.bind (List.find (\<lambda>k. bf H k) [0..<n])
     (\<lambda>k. if (H+7) div 8 \<le> wt (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (band_cut_test L T G (\<lambda>i. wt i)) [4*G*k+G..<4*G*k+3*G]))"

definition rchoose :: "nat \<Rightarrow> band_choice option tick" where
  "rchoose H = do {
     c0 \<leftarrow> adv mass ps 0 (0, 0);
     b \<leftarrow> bpass H (0, fst c0, snd c0, None);
     (case snd (snd (snd b)) of None \<Rightarrow> tret None
      | Some (k, s1) \<Rightarrow> do {
          heavy \<leftarrow> step 4 ((H+7) div 8 \<le> s1);
          if heavy then tret (Some (Heavy_Block k)) else do {
            a \<leftarrow> step 4 (4*G*k + G);
            ra \<leftarrow> step 4 (D * a div S);
            ca \<leftarrow> adv mass ps ra (0, 0);
            e \<leftarrow> step 4 (4*G*k + 3*G);
            sp \<leftarrow> spass e (a, fst ca, snd ca, None);
            tret (map_option (Light_Cut k) (snd (snd (snd sp)))) } }) }"

theorem rchoose_spec:
  "tval (rchoose H) = guarded_choice H" "ttime (rchoose H) \<le> 92 * q + 108"
proof -
  have r0: "D * 0 div S = 0" by simp
  have c0: "tval (adv mass ps 0 (0, 0)) = (ct 0, wt 0)" using adv0(1)[of mass ps 0] by simp
  have t0: "ttime (adv mass ps 0 (0, 0)) \<le> 6 * q + 3" using adv0(2)[of mass ps 0] cnt_le[of ps 0] by linarith
  note B = bpass_spec[where H=H]
  let ?x0 = "(0::nat, ct 0, wt 0, None :: (nat \<times> nat) option)"
  note ch = guarded_choice_def[of H]
  have "tval (rchoose H) = guarded_choice H \<and> ttime (rchoose H) \<le> 92 * q + 108"
  proof (cases "snd (snd (snd (tval (bpass H ?x0))))")
    case None
    have f: "List.find (\<lambda>k. bf H k) [0..<n] = None" using B(1) None by simp
    have "tval (rchoose H) = None" "ttime (rchoose H) = ttime (adv mass ps 0 (0, 0)) + ttime (bpass H ?x0)"
      using None by (simp_all add: rchoose_def c0)
    then show ?thesis using f ch t0 B(2) by simp
  next
    case (Some ks)
    obtain k s1 where ks: "ks = (k, s1)" by (cases ks)
    have f: "List.find (\<lambda>k. bf H k) [0..<n] = Some k" and s1: "s1 = wt (4*G*Suc k)" using B(1) Some ks by simp_all
    have bk: "bf H k" using f by (auto simp: find_Some_iff)
    show ?thesis
    proof (cases "(H+7) div 8 \<le> s1")
      case True
      have "tval (rchoose H) = Some (Heavy_Block k)" "ttime (rchoose H) = ttime (adv mass ps 0 (0, 0)) + ttime (bpass H ?x0) + 4"
        using Some ks True by (simp_all add: rchoose_def c0)
      then show ?thesis using f ch t0 B(2) True s1 by simp
    next
      case False
      have light: "dy_block L T G (\<lambda>i. wt i) k" using bk False s1 by simp
      let ?a = "4*G*k + G" and ?e = "4*G*k + 3*G"
      have ca: "tval (adv mass ps (D * ?a div S) (0, 0)) = (ct ?a, wt ?a)" using adv0(1)[of mass ps "D * ?a div S"] by simp
      have ta: "ttime (adv mass ps (D * ?a div S) (0, 0)) \<le> 6 * q + 3"
        using adv0(2)[of mass ps "D * ?a div S"] cnt_le[of ps "D * ?a div S"] by linarith
      note SP = spass_spec[of ?a ?e]
      have ae: "?a \<le> ?e" by simp
      have same: "List.find (band_cut_test L T G (\<lambda>i. wt i)) [?a..<?e] = List.find (dy_shell L T (\<lambda>i. wt i)) [?a..<?e]"
      proof (rule find_cong)
        fix i assume "i \<in> set [?a..<?e]"
        then have i: "?a \<le> i" "i < ?e" by simp_all
        show "band_cut_test L T G (\<lambda>i. wt i) i = dy_shell L T (\<lambda>i. wt i) i"
          by (rule light_block_cut[OF _ light i]) (rule wt_mono)
      qed simp
      have v: "tval (rchoose H) = map_option (Light_Cut k) (snd (snd (snd (tval (spass ?e (?a, ct ?a, wt ?a, None))))))"
        using Some ks False by (simp add: rchoose_def c0 ca)
      have tm: "ttime (rchoose H) = ttime (adv mass ps 0 (0, 0)) + ttime (bpass H ?x0) + 16
          + ttime (adv mass ps (D * ?a div S) (0, 0)) + ttime (spass ?e (?a, ct ?a, wt ?a, None))"
        using Some ks False by (simp add: rchoose_def c0 ca)
      have "tval (rchoose H) = guarded_choice H" using v SP(1)[OF ae] same ch f False s1 by simp
      moreover have "ttime (rchoose H) \<le> 92 * q + 108" using tm t0 B(2) ta SP(2)[OF ae] by linarith
      ultimately show ?thesis by blast
    qed
  qed
  then show "tval (rchoose H) = guarded_choice H" "ttime (rchoose H) \<le> 92 * q + 108" by blast+
qed

subsection \<open>Magnitudes\<close>

text \<open>The reader stores cursor positions and prefix masses, block and shell indices below
  \<open>4 G (n + 1)\<close>, radii below \<open>D\<close> times that, plus the band width \<open>w\<close>, and table values
  below \<open>T\<close>.\<close>

definition rconst :: "nat \<Rightarrow> bool" where
  "rconst B \<longleftrightarrow> q \<le> B \<and> vol_pts mass ps \<le> B \<and> 4*G*Suc n \<le> B \<and> D * (4*G*Suc n) + w \<le> B \<and> T \<le> B \<and> n \<le> B"

lemma rad_mag: "x \<le> 4*G*Suc n \<Longrightarrow> D * x div S \<le> D * (4*G*Suc n)"
  by (meson div_le_dividend le_trans mult_le_mono2)

lemma wt_le: "wt i \<le> vol_pts mass ps"
  using at_ct[of i] vol_take_le[of mass "ct i" ps] by simp

lemma dtab_le: "dtab btab T x \<le> T"
proof -
  have "dtab btab T x = bits (T div x) - 1" using deficit_tab[of x] by (simp add: deficit_def)
  also have "\<dots> \<le> T div x" using bits_le_self[of "T div x"] by simp
  also have "\<dots> \<le> T" by (rule div_le_dividend)
  finally show ?thesis .
qed

lemma bbody_mag:
  assumes I: "BI H x" and live: "(\<lambda>(k, p, s, res). res = None \<and> k < n) x" and C: "rconst B"
  shows "tmag (bbody H x) \<le> B"
proof -
  obtain k p s res where x: "x = (k, p, s, res)" by (cases x)
  have r: "res = None" "k < n" using live by (simp_all add: x)
  have pk: "p = ct (4*G*k)" "s = wt (4*G*k)" using I r by (simp_all add: x BI_def)
  let ?r = "D * (4*G*Suc k) div S"
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B"
    using C by (simp_all add: rconst_def)
  have kX: "4*G*Suc k \<le> 4*G*Suc n" using r(2) by simp
  have rB: "?r \<le> B" using rad_mag[OF kX] cB(4) by linarith
  have pc: "p \<le> cnt ps ?r" using pk(1) ct_mono[of "4*G*k" "4*G*Suc k"] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk(1,2) at_ct by simp
  have A: "tmag (adv mass ps ?r (p, s)) \<le> B" by (rule adv_mag[OF pc sc cB(1,2)])
  have c: "tval (adv mass ps ?r (p, s)) = (ct (4*G*Suc k), wt (4*G*Suc k))" using adv_spec(1)[OF pc sc] by simp
  have cq: "ct (4*G*Suc k) \<le> B" "wt (4*G*Suc k) \<le> B"
    by (rule le_trans[OF cnt_le cB(1)], rule le_trans[OF wt_le cB(2)])
  have dB: "dtab btab T (wt (4*G*Suc k)) \<le> B" using dtab_le cB(5) le_trans by blast
  have kB: "Suc k \<le> B" using r(2) C by (simp add: rconst_def)
  let ?c = "adv mass ps ?r (p, s)"
  let ?h = "(H+7) div 8 \<le> snd (tval ?c) \<or> snd (tval ?c) - s \<le> s * (dtab btab T (snd (tval ?c)) * G) div (12*L)"
  let ?l = "if ?h then step 1 (k, fst (tval ?c), snd (tval ?c), Some (k, snd (tval ?c)))
    else step 1 (Suc k, fst (tval ?c), snd (tval ?c), None)"
  have tm: "tmag (bbody H x) = max (mag ?r) (max (tmag ?c) (max (mag (dtab btab T (snd (tval ?c)))) (max (mag ?h) (tmag ?l))))"
    unfolding bbody_def x prod.case tmag_simps tick_simps by (rule refl)
  have cv: "fst (tval ?c) \<le> B" "snd (tval ?c) \<le> B" unfolding c using cq by simp_all
  have dv: "mag (dtab btab T (snd (tval ?c))) \<le> B" unfolding c using dB by simp
  have st: "mag (k, fst (tval ?c), snd (tval ?c), Some (k, snd (tval ?c))) \<le> B"
    "mag (Suc k, fst (tval ?c), snd (tval ?c), None :: (nat \<times> nat) option) \<le> B"
    using cv kB by simp_all
  have last: "tmag ?l \<le> B" using st by (cases ?h) simp_all
  have mb: "mag ?h \<le> B" by simp
  have rm: "mag ?r \<le> B" using rB by simp
  show ?thesis unfolding tm max.bounded_iff using rm A dv mb last by blast
qed

lemma bpass_mag:
  assumes C: "rconst B"
  shows "tmag (bpass H (0, ct 0, wt 0, None)) \<le> B"
proof -
  have body: "BI H (tval (bbody H x)) \<and> (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody H x))
      < (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x \<and> tmag (bbody H x) \<le> B"
    if "BI H x" "(\<lambda>(k, p, s, res). res = None \<and> k < n) x" for x
  proof -
    have "BI H (tval (bbody H x)) \<and> (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody H x))
      < (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x"
      using bpass_body[OF that] by blast
    then show ?thesis using bbody_mag[OF that C] by blast
  qed
  show ?thesis unfolding bpass_def
    by (rule twhile_mag(2)[where P = "BI H", OF _ body]) (simp_all add: BI_def cnt_le)
qed

lemma sbody_mag:
  assumes I: "SI a e x" and live: "(\<lambda>(i, p, s, res). res = None \<and> i < e) x" and C: "rconst B" and eX: "e \<le> 4*G*Suc n"
  shows "tmag (sbody x) \<le> B"
proof -
  obtain i p s res where x: "x = (i, p, s, res)" by (cases x)
  have r: "res = None" "i < e" using live by (simp_all add: x)
  have pk: "p = ct i" "s = wt i" using I r by (simp_all add: x SI_def)
  let ?r = "D * Suc i div S"
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B"
    using C by (simp_all add: rconst_def)
  have iX: "Suc i \<le> 4*G*Suc n" using r(2) eX by simp
  have rB: "?r \<le> B" using rad_mag[OF iX] cB(4) by linarith
  have pc: "p \<le> cnt ps ?r" using pk(1) ct_mono[of i "Suc i"] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk at_ct by simp
  have A: "tmag (adv mass ps ?r (p, s)) \<le> B" by (rule adv_mag[OF pc sc cB(1,2)])
  have c: "tval (adv mass ps ?r (p, s)) = (ct (Suc i), wt (Suc i))" using adv_spec(1)[OF pc sc] by simp
  have cq: "ct (Suc i) \<le> B" "wt (Suc i) \<le> B"
    by (rule le_trans[OF cnt_le cB(1)], rule le_trans[OF wt_le cB(2)])
  have dB: "dtab btab T s \<le> B" using dtab_le cB(5) le_trans by blast
  have iB: "Suc i \<le> B" using iX cB(3) by linarith
  let ?c = "adv mass ps ?r (p, s)"
  let ?h = "snd (tval ?c) - s \<le> s * dtab btab T s div (24*L)"
  let ?l = "if ?h then step 1 (i, fst (tval ?c), snd (tval ?c), Some i) else step 1 (Suc i, fst (tval ?c), snd (tval ?c), None)"
  have tm: "tmag (sbody x) = max (mag ?r) (max (tmag ?c) (max (mag (dtab btab T s)) (max (mag ?h) (tmag ?l))))"
    unfolding sbody_def x prod.case tmag_simps tick_simps by (rule refl)
  have cv: "fst (tval ?c) \<le> B" "snd (tval ?c) \<le> B" unfolding c using cq by simp_all
  have st: "mag (i, fst (tval ?c), snd (tval ?c), Some i) \<le> B"
    "mag (Suc i, fst (tval ?c), snd (tval ?c), None :: nat option) \<le> B"
    using cv iB by simp_all
  have last: "tmag ?l \<le> B" using st by (cases ?h) simp_all
  have mb: "mag ?h \<le> B" by simp
  have rm: "mag ?r \<le> B" "mag (dtab btab T s) \<le> B" using rB dB by simp_all
  show ?thesis unfolding tm max.bounded_iff using rm A mb last by blast
qed

lemma spass_mag:
  assumes ae: "a \<le> e" and eX: "e \<le> 4*G*Suc n" and C: "rconst B"
  shows "tmag (spass e (a, ct a, wt a, None)) \<le> B"
proof -
  have body: "SI a e (tval (sbody x)) \<and> smu e (tval (sbody x)) < smu e x \<and> tmag (sbody x) \<le> B"
    if "SI a e x" "(\<lambda>(i, p, s, res). res = None \<and> i < e) x" for x
    using spass_body[OF that] sbody_mag[OF that C eX] by blast
  show ?thesis unfolding spass_def
    by (rule twhile_mag(2)[where P = "SI a e", OF _ body]) (use ae in \<open>simp_all add: SI_def cnt_le\<close>)
qed

lemma find_upt_range: "List.find P [a..<b] = Some k \<Longrightarrow> a \<le> k \<and> k < b"
  by (auto simp: find_Some_iff)

theorem rchoose_mag:
  assumes C: "rconst B"
  shows "tmag (rchoose H) \<le> B" "\<forall>z. tval (rchoose H) = Some z \<longrightarrow> block_of z < n \<and>
    (\<forall>k i. z = Light_Cut k i \<longrightarrow> i < 4*G*k + 3*G)"
proof -
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B" "n \<le> B"
    using C by (simp_all add: rconst_def)
  note ch = guarded_choice_def[of H]
  show "\<forall>z. tval (rchoose H) = Some z \<longrightarrow> block_of z < n \<and> (\<forall>k i. z = Light_Cut k i \<longrightarrow> i < 4*G*k + 3*G)"
  proof (intro allI impI)
    fix z assume "tval (rchoose H) = Some z"
    then have b: "Option.bind (List.find (\<lambda>k. bf H k) [0..<n])
     (\<lambda>k. if (H+7) div 8 \<le> wt (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (band_cut_test L T G (\<lambda>i. wt i)) [4*G*k+G..<4*G*k+3*G])) = Some z"
      unfolding rchoose_spec(1)[where H=H] ch .
    then obtain k where k: "List.find (\<lambda>k. bf H k) [0..<n] = Some k"
      and z: "(if (H+7) div 8 \<le> wt (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (band_cut_test L T G (\<lambda>i. wt i)) [4*G*k+G..<4*G*k+3*G])) = Some z"
      unfolding bind_eq_Some_conv by blast
    have kn: "k < n" using find_upt_range[OF k] by simp
    show "block_of z < n \<and> (\<forall>k i. z = Light_Cut k i \<longrightarrow> i < 4*G*k + 3*G)"
    proof (cases "(H+7) div 8 \<le> wt (4*G*Suc k)")
      case True
      have "z = Heavy_Block k" using z unfolding if_P[OF True] by simp
      then show ?thesis using kn by (simp add: block_of_def)
    next
      case False
      have "map_option (Light_Cut k) (List.find (band_cut_test L T G (\<lambda>i. wt i)) [4*G*k+G..<4*G*k+3*G]) = Some z"
        using z unfolding if_not_P[OF False] .
      then obtain i where i: "List.find (band_cut_test L T G (\<lambda>i. wt i)) [4*G*k+G..<4*G*k+3*G] = Some i" "Light_Cut k i = z"
        unfolding map_option_eq_Some by blast
      have "i < 4*G*k+3*G" using find_upt_range[OF i(1)] by simp
      then show ?thesis using i(2) kn by (auto simp: block_of_def)
    qed
  qed
  have c0: "tval (adv mass ps 0 (0, 0)) = (ct 0, wt 0)" using adv0(1)[of mass ps 0] by simp
  have a0: "tmag (adv mass ps 0 (0, 0)) \<le> B" by (rule adv0_mag[OF cB(1,2)])
  let ?x0 = "(0::nat, ct 0, wt 0, None :: (nat \<times> nat) option)"
  have bp: "tmag (bpass H ?x0) \<le> B" by (rule bpass_mag[OF C])
  have mb: "\<And>x::bool. mag x \<le> B" by simp
  note BS = bpass_spec(1)[where H=H]
  show "tmag (rchoose H) \<le> B"
  proof (cases "snd (snd (snd (tval (bpass H ?x0))))")
    case None
    have tm: "tmag (rchoose H) = max (tmag (adv mass ps 0 (0, 0))) (max (tmag (bpass H ?x0)) (mag (None :: band_choice option)))"
      unfolding rchoose_def tmag_simps tick_simps c0 fst_conv snd_conv None option.case by (rule refl)
    show ?thesis unfolding tm max.bounded_iff using a0 bp by simp
  next
    case (Some ks)
    obtain k s1 where ks: "ks = (k, s1)" by (cases ks)
    have f: "List.find (\<lambda>k. bf H k) [0..<n] = Some k" using BS Some ks by simp
    have kn: "k < n" using find_upt_range[OF f] by simp
    have gk: "4*G*k \<le> 4*G*n" using kn by simp
    have kX: "4*G*k + 3*G \<le> 4*G*Suc n" "4*G*k + G \<le> 4*G*Suc n" using gk unfolding mult_Suc_right by linarith+
    have kB: "4*G*k + 3*G \<le> B" "4*G*k + G \<le> B" "k \<le> B" using kX cB(3,6) kn by linarith+
    let ?a = "4*G*k + G" and ?e = "4*G*k + 3*G"
    have ra: "mag (D * ?a div S) \<le> B" using rad_mag[OF kX(2)] cB(4) by simp
    have ka: "mag ?a \<le> B" "mag ?e \<le> B" using kB by simp_all
    have ca: "tval (adv mass ps (D * ?a div S) (0, 0)) = (ct ?a, wt ?a)" using adv0(1)[of mass ps] by simp
    have aM: "tmag (adv mass ps (D * ?a div S) (0, 0)) \<le> B" by (rule adv0_mag[OF cB(1,2)])
    have ae: "?a \<le> ?e" by simp
    have sp: "tmag (spass ?e (?a, ct ?a, wt ?a, None)) \<le> B" by (rule spass_mag[OF ae kX(1) C])
    have sv: "snd (snd (snd (tval (spass ?e (?a, ct ?a, wt ?a, None))))) = List.find (dy_shell L T wt) [?a..<?e]"
      by (rule spass_spec(1)[OF ae])
    have out0: "mag (map_option (Light_Cut k) (List.find (dy_shell L T wt) [?a..<?e])) \<le> B"
    proof (cases "List.find (dy_shell L T wt) [?a..<?e]")
      case None then show ?thesis by simp
    next
      case (Some i)
      have "i < ?e" using find_upt_range[OF Some] by simp
      then show ?thesis using Some kB by simp
    qed
    have out: "mag (map_option (Light_Cut k) (snd (snd (snd (tval (spass ?e (?a, ct ?a, wt ?a, None))))))) \<le> B"
      unfolding sv by (rule out0)
    show ?thesis
    proof (cases "(H+7) div 8 \<le> s1")
      case True
      have tm: "tmag (rchoose H) = max (tmag (adv mass ps 0 (0, 0))) (max (tmag (bpass H ?x0))
          (max (mag ((H+7) div 8 \<le> s1)) (mag (Some (Heavy_Block k)))))"
        unfolding rchoose_def tmag_simps tick_simps c0 fst_conv snd_conv Some ks option.case prod.case if_P[OF True]
        by (rule refl)
      have hk: "mag (Some (Heavy_Block k)) \<le> B" using kB by simp
      show ?thesis unfolding tm max.bounded_iff using a0 bp mb hk by blast
    next
      case False
      have tm: "tmag (rchoose H) = max (tmag (adv mass ps 0 (0, 0))) (max (tmag (bpass H ?x0)) (max (mag ((H+7) div 8 \<le> s1))
         (max (mag ?a) (max (mag (D * ?a div S)) (max (tmag (adv mass ps (D * ?a div S) (0, 0))) (max (mag ?e)
         (max (tmag (spass ?e (?a, ct ?a, wt ?a, None)))
         (mag (map_option (Light_Cut k) (snd (snd (snd (tval (spass ?e (?a, ct ?a, wt ?a, None)))))))))))))))"
        unfolding rchoose_def tmag_simps tick_simps c0 ca fst_conv snd_conv Some ks option.case prod.case if_not_P[OF False]
        by (rule refl)
      show ?thesis unfolding tm max.bounded_iff using a0 bp mb ka ra aM sp out by blast
    qed
  qed
qed

end

end
