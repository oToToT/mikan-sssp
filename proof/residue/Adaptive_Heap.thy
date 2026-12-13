section \<open>Correcting reduced costs at one scale\<close>
theory Adaptive_Heap
  imports Word_Scaling Residue_Scaling "Mikan_Math.Compact_Solver"
begin

locale compact_integer_graph =
  fixes es :: "arc list" and n s W :: nat and w :: "nat \<Rightarrow> nat \<Rightarrow> int" and T :: "nat \<Rightarrow> int"
  assumes src: "s<n" and wpos: "0<W"
    and arcs: "\<And>u v z. (u,v,z)\<in>set es \<Longrightarrow> u<n \<and> v<n \<and> z=w u v \<and> -int W\<le>z"
    and reach: "\<And>u. u<n \<Longrightarrow> reachable es s u"
begin

abbreviation "E \<equiv> {(u,v). (u,v,w u v)\<in>set es}"
abbreviation "H \<equiv> Suc(bits n)"
abbreviation "checks \<equiv> map (\<lambda>(u,v,z). z+T u-T v) es"
definition saved where "saved=fst(scan_bits H checks)"
abbreviation "g \<equiv> (2::int)^saved"
abbreviation "a \<equiv> (2::int)^(H-saved)"

lemma certified_bits: "saved\<le>H" "\<And>u v z. (u,v,z)\<in>set es \<Longrightarrow> g dvd (z+T u-T v)"
proof -
  obtain h c where scan: "scan_bits H checks=(h,c)" by (cases "scan_bits H checks")
  have eq: "saved=h" by (simp add: saved_def scan)
  have all: "h\<le>H \<and> (\<forall>z\<in>set checks. (2::int)^h dvd z)" using scan_bits_spec[OF scan, THEN conjunct2, THEN spec, of h] by simp
  show "saved\<le>H" using all eq by simp
  fix u v z assume arc: "(u,v,z)\<in>set es"
  have "z+T u-T v \<in> set checks" using imageI[OF arc, of "\<lambda>(u,v,z). z+T u-T v"] by simp
  then show "g dvd (z+T u-T v)" using all eq by blast
qed

lemma residue_model: "residue_graph es n T a g"
proof
  show "\<forall>(u,v,z)\<in>set es. v<n" using arcs by force
  show "\<And>u v z. (u,v,z)\<in>set es \<Longrightarrow> g dvd (z+T u-T v)" by (rule certified_bits)
  show "0 < a" "0 < g" by simp_all
  show "2*int n < a*g" by (rule retained_separation[OF certified_bits(1)])
qed

text \<open>Any choice of source walks suffices for the representatives.
  A directed spanning tree provides one such choice in linear time.\<close>
theorem maximal_walk_modulus:
  fixes j :: nat and tree :: "nat \<Rightarrow> arc list"
  assumes paths: "\<And>v. v<n \<Longrightarrow> is_arc_walk es s (tree v) v"
    and sums: "\<And>v. v<n \<Longrightarrow> T v=walk_weight(tree v)"
  shows "j \<le> saved \<longleftrightarrow> j\<le>H \<and> (\<forall>v xs ys. is_arc_walk es s xs v \<longrightarrow> is_arc_walk es s ys v
    \<longrightarrow> (2::int)^j dvd (walk_weight xs-walk_weight ys))"
proof
  assume j: "j \<le> saved"
  interpret R: residue_graph es n T "\<lambda>_.0" a g by (rule residue_model)
  have diff: "(2::int)^j dvd (walk_weight xs-walk_weight ys)" if x: "is_arc_walk es s xs v" and y: "is_arc_walk es s ys v" for xs ys v
  proof -
    have "g dvd (walk_weight xs-walk_weight ys)" using dvd_diff[OF R.walk_lattice[OF x] R.walk_lattice[OF y]] by simp
    then show ?thesis by (rule dvd_trans[OF le_imp_power_dvd[OF j]])
  qed
  show "j\<le>H \<and> (\<forall>v xs ys. is_arc_walk es s xs v \<longrightarrow> is_arc_walk es s ys v \<longrightarrow> (2::int)^j dvd (walk_weight xs-walk_weight ys))"
    using order_trans[OF j certified_bits(1)] diff by blast
next
  assume all: "j\<le>H \<and> (\<forall>v xs ys. is_arc_walk es s xs v \<longrightarrow> is_arc_walk es s ys v \<longrightarrow> (2::int)^j dvd (walk_weight xs-walk_weight ys))"
  have edge: "(2::int)^j dvd (z+T u-T v)" if e: "(u,v,z)\<in>set es" for u v z
  proof -
    have u: "u<n" and v: "v<n" using arcs[OF e] by blast+
    have snoc: "is_arc_walk es s (tree u@[(u,v,z)]) v" by (rule walk_snoc_arc[OF paths[OF u] e])
    have "(2::int)^j dvd (walk_weight(tree u@[(u,v,z)])-walk_weight(tree v))" using all snoc paths[OF v] by blast
    then show ?thesis by (simp only: weight_snoc sums[OF u] sums[OF v] add.commute)
  qed
  have valid: "\<forall>z\<in>set checks. (2::int)^j dvd z" using edge by (auto split: prod.splits)
  obtain h c where scan: "scan_bits H checks=(h,c)" by (cases "scan_bits H checks")
  show "j \<le> saved" using scan_bits_spec[OF scan, THEN conjunct2, THEN spec, of j] valid all by (simp add: saved_def scan)
qed

lemma tilted_nonnegative:
  assumes nz: "\<And>u v z. (u,v,z)\<in>set es \<Longrightarrow> 0\<le>a*z+2+p u-p v"
    and mem_arc: "(u,v,z)\<in>set (map (residue_graph.tilt p a) es)"
  shows "0\<le>z"
proof -
  interpret R: residue_graph es n T p a g by (rule residue_model)
  from mem_arc[unfolded set_map] obtain e where eq: "(u,v,z)=R.tilt e" and mem: "e\<in>set es" by (rule imageE)
  obtain i j x where ex: "e=(i,j,x)" by (cases e)
  show ?thesis using nz[OF mem[unfolded ex]] eq by (simp add: ex R.tilt_def)
qed

theorem no_corrections:
  assumes small: "a * int W \<le> 2"
  shows "\<not>reachable_negative_cycle es s"
    "is_shortest_distance (map (residue_graph.tilt (\<lambda>_.0) a) es) s v D \<Longrightarrow>
     is_shortest_distance es s v (residue_graph.decode T (\<lambda>_.0) a g s v D)"
proof -
  interpret R: residue_graph es n T "\<lambda>_.0" a g by (rule residue_model)
  have nz: "0\<le>a*z+2+0-0" if "(u,v,z)\<in>set es" for u v z
  proof -
    have le: "-int W\<le>z" using arcs[OF that] by blast
    from mult_left_mono[OF le, of a] small show ?thesis by simp
  qed
  have f: "\<And>u v z. (u,v,z)\<in>set R.rs \<Longrightarrow> 0\<le>z" by (rule tilted_nonnegative[OF nz])
  show "\<not>reachable_negative_cycle es s" by (rule R.original_cycles[OF f src])
  show "is_shortest_distance R.rs s v D \<Longrightarrow> is_shortest_distance es s v (R.decode s v D)" by (rule R.residue_distance[OF f src])
qed

context fixes correct :: "(nat \<Rightarrow> nat \<Rightarrow> int) \<Rightarrow> (nat \<Rightarrow> int) option \<times> nat call"
  assumes success: "\<And>c p t. correct c=(Some p,t) \<Longrightarrow> feasible E c {..<n} p"
    and complete: "\<And>c. restricted E c \<Longrightarrow> (\<And>u v. (u,v)\<in>E \<Longrightarrow> -2\<le>c u v) \<Longrightarrow> fst(correct c)\<noteq>None"
begin

interpretation S: word_scaling "{..<n}" E w W saved correct
proof
  show "finite {..<n}" by simp
  show "E\<subseteq>{..<n}\<times>{..<n}" using arcs by fastforce
  show "saved \<le> Suc(bits(card {..<n}))" using certified_bits(1) by simp
  show "0<card {..<n}" using src by simp
  show "0<W" by (rule wpos)
  show "-int W\<le>w u v" if "(u,v)\<in>E" for u v using arcs[of u v "w u v"] that by simp
  show "\<And>c p t. correct c=(Some p,t) \<Longrightarrow> feasible E c {..<n} p" by (rule success)
  show "\<And>c. restricted E c \<Longrightarrow> (\<And>u v. (u,v)\<in>E \<Longrightarrow> -2\<le>c u v) \<Longrightarrow> fst(correct c)\<noteq>None" by (rule complete)
qed

abbreviation "scaled_answer \<equiv> S.run (bits W+(H-saved)) (\<lambda>_. 0)"
definition result where "result = (if \<forall>(u,v,z)\<in>set es. 0\<le>a*z+2 then (Some (\<lambda>_. 0),[]) else scaled_answer)"

lemma vertex_walk:
  assumes "Correctness.walk E C"
  shows "\<exists>xs. is_arc_walk es (hd C) xs (last C) \<and> Correctness.cost (\<lambda>u v. w u v*a) C = a*walk_weight xs"
using assms proof (induction C rule: induct_list012)
  case 1 then show ?case by (simp add: Correctness.walk_def)
next
  case (2 x) then show ?case by (intro exI[of _ "[]"]) (simp add: walk_weight_def)
next
  case (3 x y zs)
  have arc: "(x,y,w x y)\<in>set es" and tail: "Correctness.walk E (y#zs)" using "3.prems"
    by (auto simp: Correctness.walk_def)
  obtain xs where old: "is_arc_walk es y xs (last (y#zs))" "Correctness.cost (\<lambda>u v. w u v*a) (y#zs)=a*walk_weight xs"
    using "3.IH"(2)[OF tail] by auto
  show ?case using old arc by (intro exI[of _ "(x,y,w x y)#xs"]) (simp add: weight_Cons algebra_simps)
qed

lemma clean: "S.good_cycles" if "\<not>reachable_negative_cycle es s"
proof (unfold S.good_cycles_def, simp only: card_lessThan, intro allI impI)
  fix C assume walk: "Correctness.walk E C" and len: "2\<le>length C" and close: "hd C=last C"
  have inc: "E\<subseteq>{..<n}\<times>{..<n}" using arcs by auto
  have all: "set C\<subseteq>{..<n}" by (rule walk_set_E[OF walk len inc])
  have ne: "C\<noteq>[]" using len by auto
  have "hd C<n" using all hd_in_set[OF ne] by auto
  obtain xs where xs: "is_arc_walk es (hd C) xs (last C)" "Correctness.cost (\<lambda>u v. w u v*a) C=a*walk_weight xs"
    using vertex_walk[OF walk] by blast
  have "0\<le>walk_weight xs" using reach[OF \<open>hd C<n\<close>] xs(1) close that unfolding reachable_negative_cycle_def by force
  then show "0\<le>Correctness.cost (\<lambda>u v. w u v*a) C" using xs(2) by simp
qed

lemma result_spec: "case fst result of None \<Rightarrow> reachable_negative_cycle es s | Some p \<Rightarrow> S.red 0 p"
proof -
  have direct: "S.red 0 (\<lambda>_.0)" if "\<forall>(u,v,z)\<in>set es. 0\<le>a*z+2"
    using that by (auto simp: S.red_def mult.commute)
  note run=S.run_spec[OF S.first_scale, simplified card_lessThan]
  show ?thesis using run clean direct
    by (auto simp only: result_def fst_conv split: if_splits option.splits)
qed

lemma final_lengths:
  assumes got: "fst result=Some p"
    and arc: "(u,v,z)\<in>set (map (residue_graph.tilt p a) es)"
  shows "0\<le>z"
proof -
  interpret R: residue_graph es n T p a g by (rule residue_model)
  have red: "S.red 0 p" using result_spec got by simp
  have f: "0\<le>z" if "(u,v,z)\<in>set R.rs" for u v z
  proof (rule tilted_nonnegative[OF _ that])
    fix i j x assume arc: "(i,j,x)\<in>set es"
    have eq: "x=w i j" using arcs[OF arc] by blast
    have "(i,j)\<in>E" using arc eq by simp
    then show "0\<le>a*x+2+p i-p j" using red eq by (auto simp: S.red_def mult.commute)
  qed
  show ?thesis by (rule f[OF arc])
qed

text \<open>The final nonnegative SSSP may be any correct implementation. The
  first conclusion also covers an early failure of the correction loop.\<close>
theorem original_distances:
  "fst result=None \<Longrightarrow> reachable_negative_cycle es s"
  "fst result=Some p \<Longrightarrow> \<not>reachable_negative_cycle es s \<and>
    (\<forall>v. reachable (map (residue_graph.tilt p a) es) s v \<longleftrightarrow> reachable es s v) \<and>
    (\<forall>v D. is_shortest_distance (map (residue_graph.tilt p a) es) s v D \<longrightarrow>
       is_shortest_distance es s v (residue_graph.decode T p a g s v D))"
proof -
  show "fst result=None \<Longrightarrow> reachable_negative_cycle es s" using result_spec by auto
  assume got: "fst result=Some p"
  interpret R: residue_graph es n T p a g by (rule residue_model)
  have nonneg: "\<And>u v z. (u,v,z)\<in>set R.rs \<Longrightarrow> 0\<le>z" by (rule final_lengths[OF got])
  have reach_iff: "reachable R.rs s v \<longleftrightarrow> reachable es s v" for v
  proof
    assume "reachable R.rs s v"
    then obtain ys where ys: "is_arc_walk R.rs s ys v" unfolding reachable_def by blast
    obtain xs where "is_arc_walk es s xs v" by (rule R.lift_back[OF ys])
    then show "reachable es s v" unfolding reachable_def by blast
  next
    assume "reachable es s v"
    then obtain xs where xs: "is_arc_walk es s xs v" unfolding reachable_def by blast
    show "reachable R.rs s v" unfolding reachable_def by (rule exI, rule R.forward[OF xs, THEN conjunct1])
  qed
  have ok: "\<not>reachable_negative_cycle es s" by (rule R.original_cycles; (fact nonneg | fact src))
  have dist: "is_shortest_distance es s v (R.decode s v D)" if d: "is_shortest_distance R.rs s v D" for v D
    by (rule R.residue_distance; (fact nonneg | fact src | fact d))
  show "\<not>reachable_negative_cycle es s \<and> (\<forall>v. reachable R.rs s v \<longleftrightarrow> reachable es s v) \<and>
      (\<forall>v D. is_shortest_distance R.rs s v D \<longrightarrow> is_shortest_distance es s v (R.decode s v D))"
    using ok reach_iff dist by blast
qed
end
end

subsection \<open>From nonnegative costs to final distances\<close>

unbundle bit_operations_syntax

lemma map_reduced_rows:
  assumes row: "\<And>u e. u<n \<Longrightarrow> e\<in>set(out_edges st u) \<Longrightarrow>
      (u,to!e,red to sc pr u e)=f(u,to!e,raw!e)"
  shows "rarcs n st to sc pr=map f (arcs n st to raw)"
  unfolding rarcs_def arcs_def map_concat map_map
  by (intro arg_cong[where f=concat] map_cong refl; simp add: comp_def row)

text \<open>The native decoder keeps the low word of each tree sum. Masking a
  wrapped difference gives the same remainder for every retained width.\<close>
lemma wrapped_excess:
  fixes x r :: int assumes h: "h\<le>b"
  shows "(take_bit b (take_bit b x - take_bit b r) AND mask h) = (x-r) mod 2^h"
proof -
  have eq: "take_bit b (take_bit b x - take_bit b r)=take_bit b (x-r)" by (rule take_bit_diff)
  show ?thesis by (simp only: take_bit_eq_mask[symmetric] eq take_bit_take_bit min_absorb1[OF h];
      simp add: take_bit_eq_mod)
qed

definition decode_heap where
  "decode_heap n st to raw T p h =
    (let sh=Suc(bits n)-h; a=(2::int)^sh
     in map_option (\<lambda>(lab,fin,heap). map (\<lambda>v.
       let q=(lab!v+p v-p 0) div a in q - ((q-(T v-T 0)) AND mask h)) [0..<n])
       (drun n st to (map ((*) a) raw) (map p [0..<n])))"

locale residue_csr =
  G: compact_integer_graph "arcs n st to raw" n 0 W w T
  for n W :: nat and st to :: "nat list" and raw :: "int list"
    and w :: "nat \<Rightarrow> nat \<Rightarrow> int" and T :: "nat \<Rightarrow> int" +
  assumes rows: "csr n st to raw"
begin

abbreviation "input \<equiv> arcs n st to raw"
abbreviation "scaled \<equiv> map ((*) G.a) raw"
abbreviation "price p \<equiv> map p [0..<n]"

definition finish_heap where
  "finish_heap p = map_option (\<lambda>(lab,fin,h).
     map (\<lambda>v. residue_graph.decode T p G.a G.g 0 v (lab!v)) [0..<n])
     (drun n st to scaled (price p))"

lemma executable_heap: "decode_heap n st to raw T p G.saved = finish_heap p"
proof -
  interpret R: residue_graph input n T p G.a G.g by (rule G.residue_model)
  show ?thesis by (simp only: decode_heap_def Let_def finish_heap_def R.decode_remainder
    take_bit_eq_mask[symmetric] take_bit_eq_mod)
qed

lemma heap_lengths: "rarcs n st to scaled (price p)=map (residue_graph.tilt p G.a) input"
proof -
  interpret R: residue_graph input n T p G.a G.g by (rule G.residue_model)
  have entry: "red to scaled (price p) u e=G.a*(raw!e)+2+p u-p(to!e)"
    if u: "u<n" and e: "e\<in>set(out_edges st u)" for u e
  proof -
    have el: "e<length to" by (rule out_edges_bound[OF rows u e])
    have "e<length raw" "to!e<n" using rows el by (simp_all add: csr_def)
    then show ?thesis using u by (simp add: red_def)
  qed
  show ?thesis by (rule map_reduced_rows) (simp add: R.tilt_def entry)
qed

text \<open>Return the label vector produced by the same stale-entry heap loop
  as the verified entry. At this level costs and array indices are mathematical
  integers and naturals. Empty-heap termination follows from its step measure.\<close>
theorem finish_heap_exact:
  assumes feasible: "\<And>u v z. (u,v,z)\<in>set(map (residue_graph.tilt p G.a) input) \<Longrightarrow> 0\<le>z"
  obtains xs where "finish_heap p=Some xs" "length xs=n" "\<not>reachable_negative_cycle input 0"
    "\<And>v. v<n \<Longrightarrow> is_shortest_distance input 0 v (xs!v)"
proof -
  interpret R: residue_graph input n T p G.a G.g by (rule G.residue_model)
  have pre: "nonnegative_csr n st to scaled (price p)"
  proof -
    have csr: "csr n st to scaled" using rows by (simp add: csr_def)
    have nonneg: "0\<le>red to scaled (price p) u e" if "u<n" "e\<in>set(out_edges st u)" for u e
    proof -
      have "(u,to!e,red to scaled (price p) u e)\<in>set(rarcs n st to scaled (price p))"
        unfolding in_rarcs using that by blast
      then show ?thesis unfolding heap_lengths by (rule feasible)
    qed
    show ?thesis using nonneg csr G.src by (simp add: nonnegative_csr_def)
  qed
  obtain lab fin where run: "drun n st to scaled (price p)=Some(lab,fin,[])"
    and inv: "dinv n st to scaled (price p) (lab,fin,[])" by (rule drun_final_unbounded[OF pre])
  let ?xs="map (\<lambda>v. R.decode 0 v (lab!v)) [0..<n]"
  have answer: "finish_heap p=Some ?xs" by (simp add: finish_heap_def run)
  have exact: "is_shortest_distance input 0 v (?xs!v)" if v: "v<n" for v
  proof -
    obtain path where path: "is_arc_walk input 0 path v" using G.reach[OF v] unfolding reachable_def by blast
    have rr: "reachable R.rs 0 v" unfolding reachable_def by (rule exI, rule R.forward[OF path, THEN conjunct1])
    have flag: "fin!v" using dijkstra_final_unbounded(1)[OF pre inv v, unfolded heap_lengths] rr by simp
    have dist: "is_shortest_distance R.rs 0 v (lab!v)" by (rule dijkstra_final_unbounded(2)[OF pre inv v flag, unfolded heap_lengths])
    have "is_shortest_distance input 0 v (R.decode 0 v (lab!v))" by (rule R.residue_distance; (fact feasible | fact G.src | fact dist))
    then show ?thesis using v by simp
  qed
  have no: "\<not>reachable_negative_cycle input 0" by (rule R.original_cycles; (fact feasible | fact G.src))
  show thesis by (rule that[OF answer _ no exact]) simp
qed

theorem direct_heap:
  assumes small: "G.a * int W \<le> 2"
  obtains xs where "finish_heap (\<lambda>_.0)=Some xs" "length xs=n" "\<not>reachable_negative_cycle input 0"
    "\<And>v. v<n \<Longrightarrow> is_shortest_distance input 0 v (xs!v)"
proof -
  have nz: "0\<le>G.a*z+2+0-0" if "(u,v,z)\<in>set input" for u v z
  proof -
    have le: "-int W\<le>z" using G.arcs[OF that] by blast
    from mult_left_mono[OF le, of G.a] small show ?thesis by simp
  qed
  have f: "\<And>u v z. (u,v,z)\<in>set(map (residue_graph.tilt (\<lambda>_.0) G.a) input) \<Longrightarrow> 0\<le>z"
    by (rule G.tilted_nonnegative[OF nz])
  show thesis
    apply (rule finish_heap_exact[where p="\<lambda>_.0"])
     apply (fact f)
    by (rule that; assumption)
qed
end

end
