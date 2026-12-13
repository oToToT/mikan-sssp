section \<open>Two-grid answers against the Graph Library\<close>
theory Grid_Library
  imports Library_Agreement "Mikan_Batch_Signed.Grid_Public"
begin

theorem grid_public_graph_correct:
  "grid_public n A s = Some r \<Longrightarrow> graph_answer n A s r"
  by (subst graph_answer_iff[symmetric]) (rule grid_public_correct(2))

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms grid_public_graph_correct})
  then () else error "Unexpected oracle in the two-grid Graph Library proof"
\<close>

end
