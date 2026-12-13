section \<open>Returning the cycle in the original vertex names\<close>
theory Cycle_Lift
  imports Cycle_Rows_W
begin

definition cycle_witness :: "arc list \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> bool" where
  "cycle_witness A s zs \<longleftrightarrow> (\<exists>v. reachable A s v \<and> is_arc_walk A v zs v \<and>
       walk_weight zs < 0 \<and> distinct (targets zs))"

lemma cycle_witness_sound:
  "cycle_witness A s zs \<Longrightarrow> reachable_negative_cycle A s"
  unfolding cycle_witness_def reachable_negative_cycle_def by blast

definition restore_arc :: "nat list \<Rightarrow> arc \<Rightarrow> arc" where
  "restore_arc ns x = (ns!fst x,ns!fst (snd x),snd (snd x))"

definition cycle_arc :: "nat list \<Rightarrow> (nat\<Rightarrow>nat\<Rightarrow>int) \<Rightarrow> nat \<times> nat \<Rightarrow> arc" where
  "cycle_arc ns w e = (ns!fst e,ns!snd e,w (fst e) (snd e))"

lemma cycle_as_walk:
  assumes ne: "xs\<noteq>[]" and arcs: "set (map (cycle_arc ns w) (edges_of xs)) \<subseteq> set A"
  shows "is_arc_walk A (ns!hd xs) (map (cycle_arc ns w) (edges_of xs)) (ns!last xs)"
  using ne arcs
proof (induction xs rule: induct_list012)
  case (3 x y zs)
  have arc: "(ns!x,ns!y,w x y)\<in>set A"
    and tail: "set (map (cycle_arc ns w) (edges_of (y#zs))) \<subseteq> set A"
    using "3.prems"(2) by (simp_all add: cycle_arc_def)
  show ?case using "3.IH"(2)[OF _ tail] arc by (simp add: cycle_arc_def)
qed simp_all

lemma cycle_as_weight:
  "walk_weight (map (cycle_arc ns w) (edges_of xs)) = vweight w xs"
  unfolding walk_weight_def Correctness.cost_def
  by (simp add: cycle_arc_def comp_def case_prod_unfold)

lemma cycle_as_targets:
  "targets (map (cycle_arc ns w) (edges_of xs)) = map ((!) ns) (tl xs)"
  using arg_cong[where f="map ((!) ns)", OF edge_targets[of xs]]
  by (simp add: cycle_arc_def comp_def)

context unbounded_compaction
begin

abbreviation "cycle_values ids \<equiv> map (\<lambda>i. restore_arc ns (C!i)) ids"

lemma value_by_index:
  assumes i: "i<length C"
  shows "restore_arc ns (C!i)\<in>set A"
    "restore_arc ns (C!i) = cycle_arc ns edgeweight (tails C!i,targets C!i)"
proof -
  obtain u v z where e: "C!i=(u,v,z)" by (cases "C!i")
  have mem: "(u,v,z)\<in>set C" using nth_mem[OF i] by (simp only: e)
  show "restore_arc ns (C!i)\<in>set A" using D.lift_edge[OF mem] by (simp add: restore_arc_def e)
  have id: "i<P.arc_count" using i by simp
  have w: "edgeweight u v = z" using P.arc_ids(4)[OF id, of edgeweight]
    by (simp add: original_weights i e)
  show "restore_arc ns (C!i) = cycle_arc ns edgeweight (tails C!i,targets C!i)"
    by (simp add: restore_arc_def cycle_arc_def e i w)
qed

lemma restore_ids:
  assumes neg: "P.negative_ids ids"
  shows "cycle_witness A source (cycle_values ids)" "length ids \<le> rN"
    "\<forall>i\<in>set ids. i<length C"
proof -
  obtain xs where loop: "simple_loop P.edges xs" "vweight edgeweight xs<0"
    and good: "\<forall>i\<in>set ids. i<P.arc_count"
    and seq: "map (\<lambda>i. (tails C!i,targets C!i)) ids=edges_of xs"
    using neg unfolding P.negative_ids_def by blast
  show bound: "\<forall>i\<in>set ids. i<length C" using good by simp
  have w: "vwalk P.edges xs" and len: "2\<le>length xs" and endp: "hd xs=last xs"
    and d: "distinct (tl xs)" using loop(1) unfolding simple_loop_def closed_walk_def by blast+
  have ne: "xs\<noteq>[]" using w unfolding Correctness.walk_def by blast
  have es: "P.edges \<subseteq> P.V \<times> P.V" using P.find_arc(1,2) by auto
  have vs: "set xs \<subseteq> P.V" by (rule walk_set_E[OF w len es])
  have hd: "hd xs < rN" using vs hd_in_set[OF ne] by auto
  let ?zs = "map (cycle_arc ns edgeweight) (edges_of xs)"
  have eq: "cycle_values ids = ?zs" unfolding seq[symmetric] map_map
    by (rule map_cong[OF refl], subst comp_apply, rule value_by_index(2), use bound in blast)
  have arcs: "set ?zs \<subseteq> set A" unfolding eq[symmetric] using value_by_index(1) bound by auto
  have walk: "is_arc_walk A (ns!hd xs) ?zs (ns!hd xs)"
    using cycle_as_walk[OF ne arcs] by (simp only: endp)
  have vs': "set (tl xs) \<subseteq> P.V" using vs by (cases xs; auto)
  have inj: "inj_on ((!) ns) (set (tl xs))"
    unfolding inj_on_def using vs' by (auto intro: D.name_unique)
  have ds: "distinct (targets ?zs)" unfolding cycle_as_targets distinct_map using d inj by simp
  show "cycle_witness A source (cycle_values ids)"
    unfolding eq cycle_witness_def
    by (intro exI[of _ "ns!hd xs"] conjI D.live[OF hd] walk ds) (simp only: cycle_as_weight loop(2))
  have b: "length (tl xs) \<le> rN" using card_mono[OF finite_lessThan vs']
    by (simp add: distinct_card[OF d])
  have "length ids=length (tl xs)" using arg_cong[where f=length, OF seq]
    arg_cong[where f=length, OF edge_targets[of xs]] by simp
  then show "length ids \<le> rN" using b by simp
qed

end

end
