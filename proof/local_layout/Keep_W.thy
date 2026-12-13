section \<open>Keeping the entire prefix of cut records\<close>
theory Keep_W
  imports "Mikan_Batch_Vcollect.Veb_Collection_Loop"
begin

hide_const (open) Correctness.cost
sepref_register mop_oarray_extract

text \<open>No compaction is needed. The loop has already placed both types
  of cut in chronological order and left all later slots empty.\<close>

abbreviation czs :: "nat \<Rightarrow> wcut option list \<Rightarrow> rtrial list" where
  "czs k cs \<equiv> map (cutab \<circ> the) (take k cs)"

lemma cut_prefix:
  assumes cuts: "cuts_ok nc cs zs"
  shows "rev zs = czs nc cs" "\<forall>q<length cs. (cs!q \<noteq> None) = (q<nc)"
  using cuts unfolding cuts_ok_def by auto

end
