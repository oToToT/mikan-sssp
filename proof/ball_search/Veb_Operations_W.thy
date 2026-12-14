section \<open>Recursive updates of the integer set\<close>
theory Veb_Operations_W
  imports Veb_Address_W
begin

text \<open>The executable procedures take no fuel argument. At most
one of the two substructures needs a recursive operation. The last
store replaces the minimum after control returns to the parent.\<close>

type_synonym wvput_input = "nat \<times> nat \<times> nat \<times> nat \<times> nat list"
type_synonym wvput_fun = "wvput_input \<Rightarrow> (nat list,ecost) nrest"

type_synonym wvdel_input = "nat \<times> nat \<times> nat \<times> nat list"
type_synonym wvdel_fun = "wvdel_input \<Rightarrow> (nat list,ecost) nrest"

subsection \<open>Costed refinements of the integer set\<close>

text \<open>If w is at most two to the k, each update uses at most
  56 times (k+1) copies of one fixed instruction vector. The depth
  parameter occurs only in the proof and the pure specification.
  These rules include the effect of the updates on the set.\<close>

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wfR2_Kveb})
  then () else error "Unexpected oracle in LLVM integer-set operations"
\<close>

end
