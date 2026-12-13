section \<open>Reusing search memory with an epoch\<close>
theory Veb_Workspace
  imports "Mikan_Batch_Vball.Veb_Budget_W" "Mikan_Batch_Vqsetup.Veb_Setup_W"
begin

type_synonym vworkspace = "int list \<times> nat list \<times> vqueue \<times> nat"

abbreviation "vworkspace_assn TY \<equiv>
  array_assn (sint_assn' TY) \<times>\<^sub>a wgs_nat TY \<times>\<^sub>a vq_assn TY \<times>\<^sub>a snat_assn' TY"

definition vworkspace_ok :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vworkspace \<Rightarrow> bool" where
  "vworkspace_ok N z w C t ws \<longleftrightarrow> (case ws of (lab,seen,q,u) \<Rightarrow>
    length lab = N \<and> length seen = N \<and> (\<forall>v<N. seen!v < t) \<and> vqrep z w C q {#} 0 \<and> u=t)"

lemma vworkspace_data:
  assumes ok: "vworkspace_ok N z w C t (lab,seen,q,u)"
  shows "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t" "vqrep z w C q {#} 0" "u=t"
  using ok unfolding vworkspace_ok_def prod.case by blast+

lemma vworkspace_epoch:
  assumes ok: "vworkspace_ok N z w C t ws"
  obtains lab seen q where "ws = (lab,seen,q,t)" "length lab = N" "length seen = N"
    "\<forall>v<N. seen!v < t" "vqrep z w C q {#} 0"
proof -
  obtain lab seen q u where ws: "ws = (lab,seen,q,u)" by (cases ws)
  note data = vworkspace_data[OF ok[unfolded ws]]
  show ?thesis by (rule that[OF ws[unfolded data(5)] data(1-4)])
qed

context bsearch
begin

lemma vworkspace_next:
  assumes post: "vball_post z w C B (lab,seen,q,pts,stop,ik)"
  shows "vworkspace_ok N z w C (Suc t) (lab,seen,q,Suc t)"
    "ball_post B (map hrec pts) (if stop then Some (int ik) else None)"
    "\<forall>K. (if stop then Some (int ik) else None) = Some K \<longrightarrow> B < layer_volume K"
  using post unfolding vball_post_def vworkspace_ok_def prod.case by auto

end

end
