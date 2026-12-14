section \<open>The band correction oracle on word rows\<close>
theory Band_Rows
  imports Band_Budget "Mikan_Scaling_Model.Staged_SSSP"
begin

text \<open>
  The band scale is \<open>L = x\<^sup>8\<close> with \<open>x = 2\<^sup>b\<close>. The recursion needs \<open>vol V \<le> 2\<^sup>L\<close>, so \<open>b\<close> is
  the least positive value with \<open>bits vol \<le> 2\<^sup>8\<^sup>b\<close>. Then \<open>L \<le> 256 \<cdot> bits vol\<close>, so
  \<open>L = \<Theta>(log vol)\<close>, and every volume below \<open>2\<^sup>2\<^sup>5\<^sup>6\<close> gets \<open>b = 1\<close> and \<open>L = 256\<close>.
\<close>

definition band_bits :: "nat \<Rightarrow> nat" where "band_bits v = Suc ((bits (bits v - 1) - 1) div 8)"
definition band_levels :: "nat \<Rightarrow> nat" where "band_levels v = (2^band_bits v)^8"

lemma band_levels_bound: "v \<le> 2^band_levels v" "1 \<le> band_bits v"
proof -
  let ?k = "bits (bits v - 1)"
  have "?k - 1 < 8 * band_bits v" unfolding band_bits_def by (rule lt_mult_suc_div) simp
  then have k: "?k \<le> 8 * band_bits v" by arith
  have "bits v - 1 < 2^?k" by (rule less_two_power_bits)
  then have "bits v \<le> 2^?k" by arith
  also have "\<dots> \<le> 2^(8 * band_bits v)" by (rule power_increasing) (use k in simp_all)
  also have "\<dots> = band_levels v" by (simp add: band_levels_def power_mult[symmetric] mult.commute)
  finally have "bits v \<le> band_levels v" .
  then have "(2::nat)^bits v \<le> 2^band_levels v" by (rule power_increasing) simp
  then show "v \<le> 2^band_levels v" using less_two_power_bits[of v] by linarith
  show "1 \<le> band_bits v" by (simp add: band_bits_def)
qed

context word_rows
begin

abbreviation "bandb \<equiv> band_bits volume"
abbreviation "bandL \<equiv> band_levels volume"
abbreviation "band_points c D \<equiv> (\<lambda>out U s. queue_view.points N (st out) (to out) (eid out) (costs c) U masses s D (\<lambda>_ h. h))"

text \<open>The shape reads its searches under doubling budgets (\<open>Band_Budget\<close>).\<close>

definition band_shape_at :: "(nat\<Rightarrow>nat\<Rightarrow>int) \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> band_node" where
  "band_shape_at c X d = band_divider.band_shape masses bandL (d div 64) d (band_points c (d div 64)) bandb
     (band_csr.budget_trial masses bandL N st to eid (costs c) (d div 64) (\<lambda>_ h. h) bandb) X"

lemma band_recursion: "recursion V ((!) masses) bandL"
proof
  show "finite V" by simp
  show "\<And>v. v\<in>V \<Longrightarrow> 1\<le>masses!v" by (simp add: masses_def)
  show "1\<le>bandL" by (simp add: band_levels_def)
  show "volume\<le>2^bandL" by (rule band_levels_bound(1))
qed

context fixes c :: "nat\<Rightarrow>nat\<Rightarrow>int" assumes low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2\<le>c u v"
begin

lemma band_search_context:
  assumes d: "2\<le>d" "d\<le>4*N"
  shows "csr_regions V masses bandL N st to eid (costs c) edges c d (\<lambda>_ h. h)"
proof (rule csr_regions.intro[OF band_recursion], rule csr_regions_axioms.intro)
  show "V\<subseteq>{..<N}" by simp
  show "2\<le>d" by (rule d(1))
  show "d\<le>4*card V" using d(2) by simp
  show "\<And>out. length(st out)=Suc N" "\<And>out. sorted(st out)" "\<And>out. st out!N=length(to out)"
    "\<And>out. length(eid out)=length(to out)" by (rule csr)+
  show "\<And>out i. i<length(to out) \<Longrightarrow> to out!i<N \<and> eid out!i<length(costs c)"
    using csr(5) by (simp add: costs_def)
  show "\<And>out x. x<N \<Longrightarrow> deg(st out) x<masses!x" by (case_tac out; simp add: masses_def)
  fix out x y k assume x: "x\<in>V" and y: "y\<in>V"
  show "(\<exists>i\<in>set(out_edges(st out) x). y=to out!i \<and> k=max 0 (costs c!(eid out!i))) =
    ((if out then (x,y)\<in>edges else (y,x)\<in>edges) \<and> k=int(nat(if out then c x y else c y x)))"
    using entry(2)[where u=x and out=out] entry(3)[where u=x and out=out and c=c] find_arc(3)[where out=out and x=x and y=y] find_arc(3)[where out=out and x=y and y=x] x y
    by (cases out; auto simp: max_def)
next
  show "\<And>k h. mset ((\<lambda>_ h. h) k h)=mset h" "\<And>k h. heap_ok h \<Longrightarrow> heap_ok ((\<lambda>_ h. h) k h)" by simp_all
qed

end

end

end
