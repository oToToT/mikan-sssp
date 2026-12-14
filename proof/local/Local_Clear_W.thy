section \<open>Returning the scratch arrays\<close>
theory Local_Clear_W
  imports Local_End_W
begin

definition wvclear :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wsized_node \<times> wrws
    \<Rightarrow> (wsized_node \<times> wrws,ecost) nrest" where
  "wvclear TY Ps np x = (case x of (nd,ua,wa,p,q,bk,Y) \<Rightarrow> doN {
     u \<leftarrow> wmark TY Ps np False ua;
     w \<leftarrow> wmark TY Ps np False wa;
     RETURN (nd,u,w,p,q,bk,Y) })"

sepref_register "wvclear TYPE('l::len2)"
sepref_def wvclear_impl is "uncurry2 (PR_CONST (wvclear TYPE('l::len2)))"
 :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
    (wsized_node_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wvclear_def
  by sepref_solver

context local_grid_ram
begin

definition split_post where
  "split_post P Ps t result \<longleftrightarrow> sized_node Ps (single_node P) (fst result) \<and>
    (\<exists>j. t\<le>j \<and> j\<le>t+single_al P+2 \<and> scratch_ok j (snd result))"

lemma wvclear_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps=P"
    and res: "end_post P Ps t x"
  shows "wvclear TYPE('l) Ps (length Ps) x \<le>
    piece_cost (split_post P Ps t) (3*length Ps+1+(3*length Ps+1+0))"
proof -
  obtain nd ua wa p q bk Z where x: "x=(nd,ua,wa,p,q,bk,Z)" by (cases x)
  note r = res[unfolded x end_post_def prod.case]
  have masks: "mask_ok P ua" "mask_ok P wa" using r by blast+
  note f = piece_fit[OF P Ps]
  have mem: "set Ps \<subseteq> {..<length ua}" "set Ps \<subseteq> {..<length wa}"
    using f(2) Ps(2) masks unfolding mask_ok_def by simp_all
  note marks = mask_mark(3)[OF f(2) Ps(2)]
  show ?thesis unfolding wvclear_def x prod.case
    apply (rule spec_bindK[OF piece_mark[OF f(3) mem(1)]], hypsubst)
    apply (rule spec_bindK[OF piece_mark[OF f(3) mem(2)]], hypsubst)
    apply (rule spec_retK)
    unfolding split_post_def fst_conv snd_conv scratch_ok_def prod.case
    using marks[OF masks(1)] marks[OF masks(2)] r by blast
qed

end
end
