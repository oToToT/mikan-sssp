section \<open>Mikan's single-source shortest path contract\<close>
theory SSSP_Spec
  imports Main
begin

text \<open>
  The dense and sparse interfaces in \<open>include/mikan/mikan.hpp\<close> accept signed
  64-bit weights. For a valid graph and source, a reachable negative cycle takes
  precedence over distance overflow. Only the final shortest distances must fit
  in a signed 64-bit integer. Walk weights use unbounded integers.
\<close>

subsection \<open>Input graph\<close>

text \<open>Vertices are numbered from zero. Each arc records its tail, head and signed
  weight. Parallel arcs and self-loops are allowed.\<close>

type_synonym arc = "nat \<times> nat \<times> int"

definition fits_signed_64_bits :: "int \<Rightarrow> bool" where
  "fits_signed_64_bits value \<longleftrightarrow> - (2 ^ 63) \<le> value \<and> value \<le> 2 ^ 63 - 1"

definition valid_input_graph :: "nat \<Rightarrow> arc list \<Rightarrow> bool" where
  "valid_input_graph vertex_count arcs \<longleftrightarrow>
     (\<forall>(tail, head, weight) \<in> set arcs.
        tail < vertex_count \<and> head < vertex_count \<and> fits_signed_64_bits weight)"

text \<open>For unbounded weights only the source and the arc endpoints need checking.\<close>

definition valid_unbounded_input :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "valid_unbounded_input vertex_count arcs source \<longleftrightarrow>
     source < vertex_count \<and>
     list_all (\<lambda>(tail, head, _). tail < vertex_count \<and> head < vertex_count) arcs"

subsection \<open>Walks and shortest distances\<close>

fun is_arc_walk :: "arc list \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "is_arc_walk arcs start [] destination \<longleftrightarrow> start = destination"
| "is_arc_walk arcs start ((tail, head, weight) # remaining) destination \<longleftrightarrow>
     (tail, head, weight) \<in> set arcs \<and> tail = start \<and>
     is_arc_walk arcs head remaining destination"

definition walk_weight :: "arc list \<Rightarrow> int" where
  "walk_weight walk = sum_list (map (\<lambda>(_, _, weight). weight) walk)"

definition reachable :: "arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "reachable arcs source vertex \<longleftrightarrow> (\<exists>walk. is_arc_walk arcs source walk vertex)"

definition reachable_negative_cycle :: "arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "reachable_negative_cycle arcs source \<longleftrightarrow>
     (\<exists>vertex cycle. reachable arcs source vertex \<and>
        is_arc_walk arcs vertex cycle vertex \<and> walk_weight cycle < 0)"

definition is_shortest_distance :: "arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> bool" where
  "is_shortest_distance arcs source vertex distance \<longleftrightarrow>
     (\<exists>walk. is_arc_walk arcs source walk vertex \<and> walk_weight walk = distance) \<and>
     (\<forall>walk. is_arc_walk arcs source walk vertex \<longrightarrow> distance \<le> walk_weight walk)"

subsection \<open>One contract for shortest paths\<close>

text \<open>The result has one optional distance per vertex. The predicate
  \<open>distance_fits\<close> specifies which distances the caller can represent.
  The C++ interface uses \<open>fits_signed_64_bits\<close>. The mathematical solver
  accepts every integer.\<close>

datatype shortest_path_result = Negative_Cycle | Overflow | Distances "int option list"

definition correct_distance_label ::
  "(int \<Rightarrow> bool) \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int option \<Rightarrow> bool" where
  "correct_distance_label distance_fits arcs source vertex label \<longleftrightarrow>
     (case label of
        None \<Rightarrow> \<not> reachable arcs source vertex
      | Some distance \<Rightarrow> is_shortest_distance arcs source vertex distance \<and>
          distance_fits distance)"

definition correct_shortest_paths ::
  "(int \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> shortest_path_result \<Rightarrow> bool" where
  "correct_shortest_paths distance_fits vertex_count arcs source answer \<longleftrightarrow>
     (case answer of
        Negative_Cycle \<Rightarrow> reachable_negative_cycle arcs source
      | Overflow \<Rightarrow> \<not> reachable_negative_cycle arcs source \<and>
          (\<exists>vertex distance. is_shortest_distance arcs source vertex distance \<and>
             \<not> distance_fits distance)
      | Distances labels \<Rightarrow> \<not> reachable_negative_cycle arcs source \<and>
          length labels = vertex_count \<and>
          (\<forall>vertex < vertex_count. correct_distance_label distance_fits arcs source vertex (labels ! vertex)))"

abbreviation correct_unbounded_shortest_paths where
  "correct_unbounded_shortest_paths \<equiv> correct_shortest_paths (\<lambda>_. True)"

end
