section \<open>Recursive calls inside counted loops\<close>
theory Loop_Mono
  imports "Mikan_Word_Ops.NREST_Loops"
begin

lemma WHILEIT_body_mono2:
  fixes f :: "'s \<Rightarrow> ('s, (char list, enat) acost) nrest" and b :: "'s \<Rightarrow> (bool, (char list, enat) acost) nrest"
  shows "mono2 (\<lambda>D s. doN { ASSERT (I s); bv \<leftarrow> b s;
    MIf bv (doN { s \<leftarrow> f s; SPECT [()\<mapsto> (cost ''call'' 1)]; D s }) (RETURNT s) })"
  by refine_mono

lemma WHILEIT_flat_mono[refine_mono]:
  fixes f f' :: "'s \<Rightarrow> ('s, (char list, enat) acost) nrest" and b :: "'s \<Rightarrow> (bool, (char list, enat) acost) nrest"
  assumes F: "\<And>s. flat_ge (f s) (f' s)"
  shows "flat_ge (monadic_WHILEIT I b f s) (monadic_WHILEIT I b f' s)"
  unfolding monadic_WHILEIT_def
  apply refine_mono
  unfolding RECT_flat_gfp_def
  apply (simp only: WHILEIT_body_mono2 if_True)
  apply (rule flatf_fp_mono)
  subgoal using WHILEIT_body_mono2[unfolded mono2_def] by blast
  subgoal using WHILEIT_body_mono2[unfolded mono2_def] by blast
  apply refine_mono
  by (rule F)

lemma WHILEIT_mono[refine_mono]:
  fixes f f' :: "'s \<Rightarrow> ('s, (char list, enat) acost) nrest" and b :: "'s \<Rightarrow> (bool, (char list, enat) acost) nrest"
  assumes F: "\<And>s. f s \<le> f' s"
  shows "monadic_WHILEIT I b f s \<le> monadic_WHILEIT I b f' s"
  unfolding monadic_WHILEIT_def
  apply refine_mono
  by (rule F)

end
