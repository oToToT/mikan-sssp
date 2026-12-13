section \<open>Three passes for two thin peels\<close>
theory Nested_Thin
  imports Capped_Geometry Nested_Grid
begin

text \<open>A pass uses indices in units of m shells. Its start index is
  also its default on an incomplete trace, so all indices stay in range.\<close>

definition gap_where :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "gap_where s m a n t = List.find (\<lambda>i. s (m*Suc i) - s (m*i) \<le> t) [a..<a+n]"

definition gap_index where
  "gap_index s m a n t = (case gap_where s m a n t of None \<Rightarrow> a | Some j \<Rightarrow> j)"

lemma gap_range:
  assumes n: "0<n"
  shows "a \<le> gap_index s m a n t" "gap_index s m a n t < a+n"
  using n unfolding gap_index_def gap_where_def
  by (auto split: option.splits dest: find_Some_iff[THEN iffD1])

lemma gap_small:
  assumes n: "0<n" and mono: "\<And>i j. i\<le>j \<Longrightarrow> s i \<le> s j"
    and mass: "s (m*(a+n)) - s (m*a) \<le> T"
  shows "s (m*Suc (gap_index s m a n (T div n))) - s (m*gap_index s m a n (T div n)) \<le> T div n"
proof -
  let ?r = "\<lambda>i. s (m*(a+i))"
  let ?f = "\<lambda>i. s (m*Suc i) - s (m*i) \<le> T div n"
  have up: "?r i \<le> ?r (Suc i)" for i by (rule mono, rule mult_le_mono2) simp
  have "?r n - ?r 0 \<le> T" using mass by simp
  then obtain i where i: "i<n" "?r (Suc i)-?r i\<le>T div n"
    using small_step[of ?r n "T div n", OF up] lt_mult_suc_div[OF n, of T] by (simp; blast)
  have "\<exists>j\<in>set [a..<a+n]. ?f j" by (intro bexI[of _ "a+i"]) (use i in simp_all)
  then obtain j where hit: "List.find ?f [a..<a+n] = Some j"
    by (cases "List.find ?f [a..<a+n]") (auto simp: find_None_iff)
  then show ?thesis unfolding gap_index_def gap_where_def by (simp; use hit in \<open>auto simp: find_Some_iff\<close>)
qed

lemma gap_local:
  assumes "\<And>i. i \<le> m*(a+n) \<Longrightarrow> s i = r i"
  shows "gap_index s m a n t = gap_index r m a n t"
proof -
  have eq: "s (m*Suc i) - s (m*i) \<le> t \<longleftrightarrow> r (m*Suc i) - r (m*i) \<le> t"
    if "i\<in>set [a..<a+n]" for i
    by (subst assms, rule mult_le_mono2, use that in simp,
        subst assms, rule mult_le_mono2, use that in simp, rule refl)
  have con: "List.find f xs = List.find g xs" if "\<And>i. i\<in>set xs \<Longrightarrow> f i=g i" for xs and f g :: "nat\<Rightarrow>bool"
    using that by (induction xs) auto
  show ?thesis unfolding gap_index_def gap_where_def by (simp only: con[OF eq])
qed

definition subwidth :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "subwidth G H = min G (H div 384)"

abbreviation "run_start G g k \<equiv> (G div g)*k + G div (4*g) :: nat"
abbreviation "run_count G g \<equiv> max 1 (2*(G div (4*g))) :: nat"

definition inner_run where
  "inner_run s G H T k = (let g = subwidth G H; n = run_count G g in
     gap_index s (4*g) (run_start G g k) n (T div H div n))"

definition fine_pick where
  "fine_pick s G H T = (let g = subwidth G H; n = run_count G g;
     k = gap_index s (4*G) 0 H (T div H); j = inner_run s G H T k
   in gap_index s 1 (4*g*j+g) (2*g) (T div H div n div (2*g)))"

locale peel_widths =
  fixes G H :: nat
  assumes G: "0<G" and H: "0<H"
    and inner: "0<subwidth G H"
    and partition: "G=subwidth G H \<or> G=4*subwidth G H*(G div (4*subwidth G H))"
begin

abbreviation "g \<equiv> subwidth G H"
abbreviation "runs \<equiv> run_count G g"
abbreviation "first k \<equiv> run_start G g k"

lemma bounds: "0<runs" "G \<le> runs*(2*g)" "g\<le>G"
proof -
  have small: "g\<le>G" by (simp add: subwidth_def)
  show "0<runs" "g\<le>G" using small by simp_all
  show "G \<le> runs*(2*g)"
  proof (cases "G=g")
    case True then show ?thesis using mult_le_mono1[of 1 runs "2*g"] by simp
  next
    case False
    have eq: "G=4*g*(G div (4*g))" using partition False by blast
    have "G = (2*(G div (4*g)))*(2*g)" by (simp only: mult_ac; use eq in \<open>simp add: mult_ac\<close>)
    also have "\<dots> \<le> runs*(2*g)" by (rule mult_le_mono1) simp
    finally show ?thesis .
  qed
qed

lemma run_extent:
  "4*G*k \<le> 4*g*first k" "4*g*(first k+runs) \<le> 4*G*Suc k"
  "G\<noteq>g \<Longrightarrow> 4*G*k+G = 4*g*first k" "G\<noteq>g \<Longrightarrow> 4*g*(first k+runs) = 4*G*k+3*G"
proof -
  have wide: "4*G*k+G = 4*g*first k \<and> 4*g*(first k+runs) = 4*G*k+3*G" if "G\<noteq>g"
  proof -
    let ?q = "G div (4*g)"
    have eq: "G=4*g*?q" using partition that by blast
    have pos: "0<?q" using eq G by (cases ?q) simp_all
    have q: "runs=2*?q" using pos by simp
    have ratio: "g*(G div g)=G" by (rule dvd_mult_div_cancel) (use eq in \<open>metis dvd_triv_left mult.assoc mult.commute\<close>)
    have step: "4*g*((G div g)*k) = 4*G*k" by (simp only: mult.assoc[symmetric] mult.assoc[of 4 g "G div g"] ratio)
    have tail: "4*g*(2*?q)=2*G" using eq by (simp only: mult.left_commute[of _ 2] mult.assoc; linarith)
    show ?thesis using eq by (simp only: q distrib_left step tail mult_Suc; linarith)
  qed
  then show "G\<noteq>g \<Longrightarrow> 4*G*k+G = 4*g*first k" "G\<noteq>g \<Longrightarrow> 4*g*(first k+runs) = 4*G*k+3*G" by blast+
  have aux: "4*G*k \<le> 4*g*first k \<and> 4*g*(first k+runs) \<le> 4*G*Suc k"
  proof (cases "G=g")
    case True
    have zero: "G div (4*g)=0" using True inner by simp
    have one: "G div g=1" using True inner by simp
    have a: "first k=k" "runs=1" by (simp_all add: zero one)
    show ?thesis by (simp only: a; simp only: True[symmetric]; simp)
  next
    case False
    show ?thesis by (simp only: conjunct1[OF wide[OF False], symmetric] conjunct2[OF wide[OF False]]; simp add: mult_Suc)
  qed
  then show "4*G*k \<le> 4*g*first k" "4*g*(first k+runs) \<le> 4*G*Suc k" by blast+
qed

lemma fine_range:
  assumes j: "first k \<le> j" "j < first k + runs"
  shows "4*G*k \<le> 4*g*j" "4*g*Suc j \<le> 4*G*Suc k"
    "4*G*k+G \<le> 4*g*j+g" "4*g*j+g+2*g \<le> 4*G*k+3*G"
proof -
  have a: "4*g*first k \<le> 4*g*j" by (rule mult_le_mono2[OF j(1)])
  have z: "4*g*Suc j \<le> 4*g*(first k+runs)" by (rule mult_le_mono2) (use j(2) in arith)
  show lo: "4*G*k \<le> 4*g*j" by (rule order_trans[OF run_extent(1) a])
  show hi: "4*g*Suc j \<le> 4*G*Suc k" by (rule order_trans[OF z run_extent(2)])
  have wide: "4*G*k+G \<le> 4*g*j \<and> 4*g*Suc j \<le> 4*G*k+3*G" if "G\<noteq>g"
    using a z by (simp only: run_extent(3)[OF that] run_extent(4)[OF that, symmetric]; blast)
  show "4*G*k+G \<le> 4*g*j+g"
    by (cases "G=g") (rule add_mono[OF lo], simp, rule order_trans[OF conjunct1[OF wide] le_add1], assumption)
  show "4*g*j+g+2*g \<le> 4*G*k+3*G"
  proof (cases "G=g")
    case True
    have a: "4*g*j \<le> 4*G*k" using hi by (simp only: mult_Suc True[symmetric]; simp)
    show ?thesis using a by (simp only: True[symmetric]; arith)
  next
    case False
    show ?thesis by (rule order_trans[OF _ conjunct2[OF wide[OF False]]]) simp
  qed
qed

lemma fine_pick_index:
  fixes s and T
  defines "k \<equiv> gap_index s (4*G) 0 H (T div H)"
    and "j \<equiv> inner_run s G H T (gap_index s (4*G) 0 H (T div H))"
    and "i \<equiv> fine_pick s G H T"
  shows "k < H" "first k \<le> j" "j < first k + runs"
    "i = gap_index s 1 (4*g*j+g) (2*g) (T div H div runs div (2*g))"
    "4*g*j+g \<le> i" "i < 4*g*j+g+2*g"
    "4*G*k+G \<le> i" "i < 4*G*k+3*G" "i+G \<le> 4*G*H"
proof -
  show k: "k < H" using gap_range(2)[where s=s and m="4*G" and a=0 and t="T div H", OF H] by (simp only: k_def add_0)
  show j: "first k \<le> j" "j < first k + runs"
    unfolding j_def k_def inner_run_def Let_def by (rule gap_range[OF bounds(1)])+
  show eq: "i = gap_index s 1 (4*g*j+g) (2*g) (T div H div runs div (2*g))"
    by (simp only: i_def j_def k_def fine_pick_def Let_def)
  have g: "0<2*g" using inner by simp
  show i: "4*g*j+g \<le> i" "i < 4*g*j+g+2*g" unfolding eq by (rule gap_range[OF g])+
  show "4*G*k+G \<le> i" by (rule order_trans[OF fine_range(3)[OF j] i(1)])
  show up: "i < 4*G*k+3*G" by (rule less_le_trans[OF i(2) fine_range(4)[OF j]])
  have "4*G*Suc k \<le> 4*G*H" by (rule mult_le_mono2) (use k in simp)
  then show "i+G \<le> 4*G*H" using up by simp
qed

lemma fine_pick_found:
  fixes s :: "nat\<Rightarrow>nat"
  assumes top: "s (4*G*H) \<le> T" and mono: "\<And>i. s i \<le> s (Suc i)"
  defines "i \<equiv> fine_pick s G H T"
  shows "\<exists>k<H. 4*G*k+G \<le> i \<and> i < 4*G*k+3*G \<and>
     s (Suc i) - s i \<le> T div H div G \<and> s (4*G*Suc k)-s (4*G*k) \<le> T div H \<and>
     (\<exists>j. 4*g*j+g \<le> i \<and> i < 4*g*j+g+2*g \<and>
       4*g*Suc j \<le> 4*G*Suc k \<and> s (4*g*Suc j)-s (4*g*j) \<le> T div H div runs)"
proof -
  let ?k = "gap_index s (4*G) 0 H (T div H)"
  let ?j = "inner_run s G H T ?k"
  note idx = fine_pick_index[where s=s and T=T, folded i_def]
  have up: "s a \<le> s b" if "a\<le>b" for a b by (rule seq_mono[where s=s, OF mono that])
  have first: "s (4*G*Suc ?k)-s (4*G*?k) \<le> T div H"
    by (rule gap_small[OF H], rule up, assumption, rule order_trans[OF diff_le_self]) (simp add: top)
  have a: "s (4*g*(first ?k+runs))-s (4*g*first ?k) \<le> T div H"
    by (rule order_trans[OF _ first], rule diff_le_mono2[THEN order_trans, rotated])
       (rule diff_le_mono[OF up[OF run_extent(2)]], rule up[OF run_extent(1)])
  have second: "s (4*g*Suc ?j)-s (4*g*?j) \<le> T div H div runs"
    unfolding inner_run_def Let_def by (rule gap_small[OF bounds(1) up a])
  have e: "s (1*(4*g*?j+g+2*g)) - s (1*(4*g*?j+g)) \<le> T div H div runs"
  proof -
    have "s (4*g*?j) \<le> s (1*(4*g*?j+g))" "s (1*(4*g*?j+g+2*g)) \<le> s (4*g*Suc ?j)"
      by (rule up, simp)+
    then show ?thesis using second by arith
  qed
  have gi: "0 < 2*g" using inner by simp
  have "s (Suc i)-s i \<le> T div H div runs div (2*g)"
    using gap_small[OF gi up e] by (simp only: idx(4) mult_1)
  also have "\<dots> = T div H div (runs*(2*g))" by (simp add: div_mult2_eq)
  also have "\<dots> \<le> T div H div G" by (rule div_le_mono2[OF G bounds(2)])
  finally have skin: "s (Suc i)-s i \<le> T div H div G" .
  show ?thesis by (intro exI[of _ ?k] conjI idx skin first exI[of _ ?j] fine_range(2)[OF idx(2,3)] second)
qed

lemma fine_local:
  assumes eq: "\<And>i. i \<le> 4*G*H \<Longrightarrow> s i = r i"
  shows "fine_pick s G H T = fine_pick r G H T"
proof -
  let ?k = "gap_index s (4*G) 0 H (T div H)"
  let ?j = "inner_run s G H T ?k"
  note idx = fine_pick_index[where s=s and T=T]
  have out: "?k = gap_index r (4*G) 0 H (T div H)" by (rule gap_local, rule eq) simp
  have lim: "4*G*Suc ?k \<le> 4*G*H" by (rule mult_le_mono2) (use idx(1) in simp)
  have run: "?j = inner_run r G H T ?k"
    unfolding inner_run_def Let_def by (rule gap_local, rule eq) (rule order_trans[OF _ order_trans[OF run_extent(2) lim]])
  have last: "1*(4*g*?j+g+2*g) \<le> 4*G*H"
    by (simp only: mult_1, rule order_trans[OF fine_range(4)[OF idx(2,3)] order_trans[OF _ lim]]) simp
  show ?thesis unfolding fine_pick_def Let_def out[symmetric] run[symmetric]
    by (rule gap_local, rule eq) (rule order_trans[OF _ last])
qed

end

context separate_grids
begin

lemma thin_local: "subwidth G0 H0 = G0"
proof -
  have "G0 \<le> x^6" by (rule power_increasing) simp_all
  then show ?thesis by (simp add: subwidth_def)
qed

lemma thin_seed: "subwidth Go He = Gi"
proof -
  have "Gi \<le> Go" by (rule power_increasing) simp_all
  then show ?thesis by (simp add: subwidth_def)
qed

lemma wide_partition:
  "Go = 4*Gi*(Go div (4*Gi))" "Go div (4*Gi) = 2^(2*b-2)"
proof -
  have ar: "2+ (2*b-2) = b*2" using bpos by arith
  have "G0 = (2::nat)^(2+(2*b-2))" by (simp only: ar power_mult)
  then have "Go = 4*Gi*2^(2*b-2)" by (simp only: nested_widths(3) power_add; simp add: mult_ac)
  then show eq: "Go div (4*Gi) = 2^(2*b-2)" by simp
  then show "Go = 4*Gi*(Go div (4*Gi))" by (simp only: eq \<open>Go = 4*Gi*2^(2*b-2)\<close>)
qed

end

end
