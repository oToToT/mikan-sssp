section \<open>Shortest paths on compact signed rows\<close>
theory Staged_SSSP
  imports Region_Trial "Mikan_Residue.Adaptive_Heap" "Mikan_Residue.Residue_Scan"
begin

locale word_rows =
  fixes N :: nat and st to eid :: "bool\<Rightarrow>nat list" and ef et :: "nat list"
  assumes npos: "0<N" and ends_len: "length et=length ef"
    and csr: "\<And>out. length(st out)=Suc N" "\<And>out. sorted(st out)" "\<And>out. st out!N=length(to out)"
      "\<And>out. length(eid out)=length(to out)"
      "\<And>out i. i<length(to out) \<Longrightarrow> to out!i<N \<and> eid out!i<length ef"
    and row: "\<And>out u i. u<N \<Longrightarrow> i\<in>set(out_edges (st out) u) \<Longrightarrow>
      (ef!(eid out!i),et!(eid out!i))=(if out then (u,to out!i) else (to out!i,u))"
    and present: "\<And>out i. i<length ef \<Longrightarrow> (let u=(if out then ef!i else et!i) in u<N \<and>
      (\<exists>e\<in>set(out_edges(st out) u). eid out!e=i))"
begin

abbreviation "V \<equiv> {..<N}"
definition edges where "edges=set(zip ef et)"
definition masses where "masses=map (\<lambda>u. Suc(deg(st True) u+deg(st False) u)) [0..<N]"
definition levels where "levels=max 256 (bits(sum_list masses))"
definition costs where "costs c=map (\<lambda>i. c (ef!i) (et!i)) [0..<length ef]"
abbreviation "volume \<equiv> sum ((!) masses) V"
lemma mass_sum: "sum_list masses=volume"
  by (simp add: masses_def sum_list_sum_nth atLeast0LessThan)

sublocale G: recursion V "(!) masses" levels
proof
  show "finite V" by simp
  show "\<And>v. v\<in>V \<Longrightarrow> 1\<le>masses!v" by (simp add: masses_def)
  show "1\<le>levels" by (simp add: levels_def)
  have "(2::nat)^bits(sum_list masses)\<le>2^levels" by (rule power_increasing) (simp_all add: levels_def)
  then show "volume\<le>2^levels" using less_two_power_bits[of "sum_list masses"] mass_sum by linarith
qed

lemma entry:
  assumes u: "u<N" and m: "i\<in>set(out_edges(st out) u)"
  shows "eid out!i<length ef"
    "(if out then (u,to out!i) else (to out!i,u))\<in>edges"
    "costs c!(eid out!i)=(if out then c u (to out!i) else c (to out!i) u)"
proof -
  have b: "i<length(to out)" using m u csr(1-3)[of out] sorted_nth_mono[where xs="st out" and i="Suc u" and j=N]
    by (auto simp: out_edges_def)
  show id: "eid out!i<length ef" using csr(5)[OF b] by blast
  have edge: "(ef!(eid out!i),et!(eid out!i))\<in>edges" unfolding edges_def
    using nth_mem[of "eid out!i" "zip ef et"] id ends_len by simp
  show "(if out then (u,to out!i) else (to out!i,u))\<in>edges" using edge row[OF u m] by simp
  have val: "costs c!(eid out!i)=c (ef!(eid out!i)) (et!(eid out!i))" by (simp add: costs_def id)
  show "costs c!(eid out!i)=(if out then c u (to out!i) else c (to out!i) u)"
    using row[OF u m] val by (cases out; simp)
qed

lemma find_arc:
  assumes "(x,y)\<in>edges"
  shows "x<N" "y<N" "\<And>out. \<exists>e\<in>set(out_edges (st out) (if out then x else y)). to out!e=(if out then y else x)"
proof -
  obtain i where i: "i<length ef" "ef!i=x" "et!i=y"
    using assms unfolding edges_def set_zip by auto
  show x: "x<N" and y: "y<N" using present[OF i(1), of True] present[OF i(1), of False] by (simp_all add: i Let_def)
  fix out
  let ?u="if out then x else y"
  obtain e where e: "e\<in>set(out_edges(st out) ?u)" "eid out!e=i" using present[OF i(1), of out] by (simp only: Let_def i; blast)
  have "?u<N" using x y by simp
  then have ends: "(ef!i,et!i)=(if out then (?u,to out!e) else (to out!e,?u))"
    using row[OF _ e(1)] by (simp only: e(2))
  show "\<exists>e\<in>set(out_edges (st out) ?u). to out!e=(if out then y else x)"
    by (rule bexI[OF _ e(1)]) (use ends in \<open>cases out; simp add: i\<close>)
qed

lemma checked_costs: "list_all (\<lambda>z. -2\<le>z) (costs c) \<longleftrightarrow> (\<forall>(u,v)\<in>edges. -2\<le>c u v)"
  by (auto simp: list_all_iff costs_def edges_def set_zip ends_len; blast)

context fixes c :: "nat\<Rightarrow>nat\<Rightarrow>int" assumes low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2\<le>c u v"
begin

lemma signed_context: "pot_ctx N (st True) (to True) (eid True) (st False) (to False) (eid False) (costs c) masses 1 384 edges c"
  by unfold_locales (auto simp: costs_def masses_def intro: csr entry[where out=True, simplified] entry[where out=False, simplified] low
     dest: find_arc(1,2) find_arc(3)[where out=True, simplified] find_arc(3)[where out=False, simplified] csr(5))

end

end

subsection \<open>Scaling and recovery of labels\<close>

context word_rows
begin

lemma public_edges:
  assumes arcs: "\<And>x y z. (x,y,z)\<in>set(arcs N (st True) (to True) raw) \<Longrightarrow> z=w x y"
  shows "edges={(x,y). (x,y,w x y)\<in>set(arcs N (st True) (to True) raw)}"
proof (intro set_eqI, clarify)
  fix x y
  show "((x,y)\<in>edges)=((x,y)\<in>{(x,y). (x,y,w x y)\<in>set(arcs N (st True) (to True) raw)})"
  proof
    assume e: "(x,y)\<in>edges"
    obtain i where i: "i\<in>set(out_edges(st True) x)" "to True!i=y" using find_arc(3)[OF e, of True, simplified] by blast
    have a: "(x,y,raw!i)\<in>set(arcs N (st True) (to True) raw)" unfolding in_arcs using i find_arc(1)[OF e] by blast
    then show "(x,y)\<in>{(x,y). (x,y,w x y)\<in>set(arcs N (st True) (to True) raw)}" using arcs[OF a] by simp
  next
    assume "(x,y)\<in>{(x,y). (x,y,w x y)\<in>set(arcs N (st True) (to True) raw)}"
    then obtain e where m: "x<N" "e\<in>set(out_edges(st True) x)" "y=to True!e" unfolding in_arcs by blast
    show "(x,y)\<in>edges" using entry(2)[OF m(1,2)] by (simp add: m)
  qed
qed

end

locale staged_sssp = word_rows N st to eid ef et +
  H: residue_csr N W "st True" "to True" raw w T
  for N st to eid ef et W raw w T
begin

lemma E: "edges=H.G.E" by (rule public_edges) (use H.G.arcs in blast)

definition solve_with_correction where
  "solve_with_correction correction =
     (case fst (H.G.result correction) of
        None \<Rightarrow> Some Negative_Cycle
      | Some prices \<Rightarrow> map_option (Distances o map Some) (H.finish_heap prices))"

lemma solve_with_correction_correct:
  assumes success: "\<And>c p t. correction c = (Some p,t) \<Longrightarrow> feasible H.G.E c V p"
      and progress: "\<And>c. restricted H.G.E c \<Longrightarrow>
        (\<And>u v. (u,v) \<in> H.G.E \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> fst (correction c) \<noteq> None"
  shows "\<exists>r. solve_with_correction correction = Some r \<and> correct_unbounded_shortest_paths N H.input 0 r"
proof (cases "fst (H.G.result correction)")
  case None
  have "reachable_negative_cycle H.input 0"
    by (rule H.G.original_distances(1)[OF success progress None])
  with None show ?thesis by (simp add: solve_with_correction_def correct_shortest_paths_def)
next
  case (Some prices)
  have nonnegative: "0 \<le> z"
    if edge: "(u,v,z) \<in> set (map (residue_graph.tilt prices H.G.a) H.input)" for u v z
    by (rule H.G.final_lengths[OF success progress Some edge])
  obtain distances where
    "H.finish_heap prices = Some distances" "length distances = N"
    "\<not> reachable_negative_cycle H.input 0"
    "\<And>v. v < N \<Longrightarrow> is_shortest_distance H.input 0 v (distances ! v)"
    by (rule H.finish_heap_exact[OF nonnegative]; blast)
  with Some show ?thesis
    by (simp add: solve_with_correction_def correct_shortest_paths_def correct_distance_label_def)
qed

end

context word_scaling
begin

fun visited_costs where
  "visited_costs 0 p=[]"
| "visited_costs (Suc j) p=(let c=capped j p in c # (case fst(correct c) of None \<Rightarrow> []
      | Some h \<Rightarrow> visited_costs j (\<lambda>v. 2*p v+h v)))"

lemma visited_scales:
  assumes "red k p"
  shows "length(visited_costs k p)=length(snd(run k p)) \<and> length(visited_costs k p)\<le>k \<and>
      (\<forall>c\<in>set(visited_costs k p). \<forall>(u,v)\<in>E. -2\<le>c u v)"
using assms proof (induction k arbitrary: p)
  case 0 then show ?case by simp
next
  case (Suc j)
  let ?c="capped j p"
  obtain h t where h: "correct ?c=(h,t)" by (cases "correct ?c")
  have low: "\<forall>(u,v)\<in>E. -2\<le>?c u v" by (auto intro: low[OF Suc.prems])
  show ?case
  proof (cases h)
    case None then show ?thesis using low by (simp add: h Let_def)
  next
    case (Some g)
    let ?p="\<lambda>v. 2*p v+g v"
    have z: "red j ?p" by (rule next_scale[OF sound[OF h[unfolded Some]]])
    obtain q ts where r: "run j ?p=(q,ts)" by (cases "run j ?p")
    show ?thesis using Suc.IH[OF z] low by (simp add: h Some Let_def r)
  qed
qed
end

context word_scaling
begin

lemma visited_capped:
  assumes "c \<in> set (visited_costs k p)"
  shows "\<exists>j q. c = capped j q"
  using assms
proof (induction k arbitrary: p)
  case 0 then show ?case by simp
next
  case (Suc k)
  have "c = capped k p \<or> (\<exists>p'. c \<in> set (visited_costs k p'))"
    using Suc.prems by (auto simp: Let_def split: option.splits)
  then show ?case using Suc.IH by blast
qed

end

lemma sum_list_const_real: "sum_list (map (\<lambda>_. r) xs) = real (length xs) * (r::real)"
  by (induction xs) (simp_all add: algebra_simps)

end
