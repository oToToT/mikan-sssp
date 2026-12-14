section \<open>Shared layout of the compact and restored distance arrays\<close>
theory Public_Output
  imports "Mikan_Merge_LLVM.Merge_W" "Mikan_Batch_Total.Grid_Input"
begin

text \<open>Flag and label arrays are separate. Tag zero represents rejected
  input, one a negative cycle, two the reserved overflow status, and three distances.\<close>

type_synonym wpub_dists = "bool list \<times> int list"
type_synonym wpub_result = "nat \<times> wpub_dists"
abbreviation "wpub_dists_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a mlab_assn TY"
abbreviation "wpub_result_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a wpub_dists_assn TY"

definition wpub_project :: "wpub_dists \<Rightarrow> nat \<Rightarrow> int option" where
  "wpub_project D i = (if fst D ! i then Some (snd D ! i) else None)"

definition wpub_observe :: "wpub_result \<Rightarrow> shortest_path_result option" where
  "wpub_observe z = (case z of (tag,ds) \<Rightarrow>
     if tag = 0 then None else if tag = 1 then Some Negative_Cycle else if tag = 2 then Some Overflow
     else Some (Distances (map (wpub_project ds) [0..<length (fst ds)])))"

end
