section \<open>Generating the LLVM library\<close>
theory Library_Export
  imports "Mikan_Entry_Checks.Hinted_Entry"
begin

text \<open>Start the large internal procedures together with the public
  functions. Calls discovered during preprocessing, including those to
  the sorting library, add their own code equations to the export.\<close>

ML_file "Entry_Export.ML"

local_setup \<open>Entry_Export.write (Path.explode "../../generated/mikan_entry.ll")
  [(@{term mikan_sparse_into}, "mikan_sparse"), (@{term mikan_dense_into}, "mikan_dense"),
   (@{term hint_fill_impl}, "mikan_hint_fill"), (@{term replay_dense}, "mikan_replay_dense"),
   (@{term replay_sparse}, "mikan_replay_sparse")]
  [@{term Split_Prog.split_prog_impl}, @{term Public_Prog.public_rest_impl},
   @{term Region_Scan.region_scan_impl}, @{term Potential_Prog.potential_impl},
   @{term Merge_Region.merge_region_impl}]\<close>

end
