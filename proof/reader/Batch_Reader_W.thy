section \<open>Reading the block fixed by a partial search trace\<close>
theory Batch_Reader_W
  imports Separate_Grids_W "Mikan_Grid_Model.Capped_Local"
begin

hide_const (open) Correctness.cost

text \<open>The two directions may both return a light cut. Keep the mass
  at the end of the chosen block so that the tie is decided exactly as
  in first_light. One further pass of the cursor suffices.\<close>

subsection \<open>Reading the end mass of a completed block in LLVM\<close>

type_synonym wbatch_answer = "bool \<times> bool \<times> nat \<times> nat \<times> nat"

abbreviation wbatch_answer_assn :: "'l::len2 itself \<Rightarrow> wbatch_answer \<Rightarrow> _ \<Rightarrow> assn" where
  "wbatch_answer_assn TY \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

definition batch_rank_abs :: "wbatch_answer \<Rightarrow> (band_choice \<times> nat) option" where
  "batch_rank_abs x = (case x of (cut,heavy,k,i,s) \<Rightarrow>
      if cut then None else Some (if heavy then Heavy_Block k else Light_Cut k i,s))"

end
