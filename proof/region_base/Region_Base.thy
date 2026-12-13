section \<open>Division, layered merges and the signed-graph charges\<close>
theory Region_Base
  imports "Mikan_Wide_Build.Assemble_W" "Mikan_Layer_Model.Layer_Bill" "Mikan_Batch_Total.Grid_Input"
begin

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms layer_model.short_llvm layer_model.long_llvm
      nested_word_ram.wassemble_wide_llvm nested_word_ram.wdriver_closed_llvm
      unbounded_compaction.grid_log_correction_charges})
  then () else error "Oracle in a dependency of the region solver"
\<close>

end
