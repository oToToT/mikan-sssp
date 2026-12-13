section \<open>Starting, stopping and reusing a word search\<close>
theory Veb_Search_W
  imports Veb_Search
begin

definition vsprice :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "vsprice R b = (2*R+15)*(2*b+2) + (2*b+2)*R + R+3"

lemma vsprice_bound: "vsprice R b \<le> (7*R+33)*(b+1)"
  unfolding vsprice_def by (simp only: algebra_simps; linarith)

context vsearch
begin

definition vspost :: "nat \<Rightarrow> 'q vsr \<Rightarrow> bool" where
  "vspost b s \<longleftrightarrow> (case s of (lab,seen,q,pts,stop,ik) \<Rightarrow>
    vsanswer b lab seen pts stop ik \<and> Q q {#} 0)"

lemma vsstart:
  assumes len: "length lab = N" "length seen = N" and old: "\<forall>v<N. seen!v < t"
    and start: "Q q {#(0,c)#} 1"
  shows "vsinv b (1+2*b) (lab[c:=0],seen[c:=t],q,[],b,False,0)"
proof -
  have marks: "\<forall>v<N. seen[c:=t]!v \<le> t" using old len(2) c by (auto simp: nth_list_update)
  have nt: "\<forall>v<N. seen!v \<noteq> t" using old by (simp add: less_imp_neq)
  have B: "binv b (lab[c:=0],seen[c:=t],[(0,c)],[],b,None)" by (rule binit[OF len nt])
  show ?thesis unfolding vsinv_def prod.case if_False
    apply (intro conjI)
       apply (simp add: len)
      apply (simp add: len)
     apply (rule marks)
    apply (rule exI, rule exI, rule conjI[OF start])
    apply (rule conjI, simp)
    apply (rule conjI, simp)
    by (rule exI[where x="[(0,c)]"], simp add: B)
qed

lemma vsfinish:
  assumes fin: "vsdone b (1+2*b) s"
  shows "(case s of (lab,seen,q,pts,bud,stop,ik) \<Rightarrow> doN {
        q \<leftarrow> clearq q; RETURN (lab,seen,q,pts,stop,ik) }) \<le> vspec Kq (vspost b) ((2*b+2)*R)"
proof -
  obtain lab seen q pts bud stop ik where s: "s=(lab,seen,q,pts,bud,stop,ik)" by (cases s)
  obtain M u where Q: "Q q M u" "size M \<le> 1+2*b" and post: "vsanswer b lab seen pts stop ik"
    using fin unfolding s vsdone_def prod.case by blast
  have bound: "(size M+1)*R + 0 \<le> (2*b+2)*R" by (simp only: add_0_right, rule mult_le_mono1, use Q(2) in arith)
  show ?thesis unfolding s prod.case
    apply (rule spec_moreK[OF _ bound])
    apply (rule spec_bindK[OF vsqueue[OF resetq[OF Q(1)]]])
    apply (rule spec_retK)
    apply (simp only: vspost_def prod.case)
    using post by blast
qed

theorem vsball_spec:
  assumes space: "length to < C"
    and len: "length lab = N" "length seen = N" and old: "\<forall>v<N. seen!v < t"
    and empty: "Q q {#} 0"
  shows "vsball TYPE('l) ins takeq liveq clearq st to eid cst ua mass cap t c b lab seen q
    \<le> vspec Kq (vspost b) (vsprice R b)"
proof -
  have room: "0 < C" using space by arith
  have zero: "int 0 \<le> cap" using cap by simp
  have idx: "c<length lab" "c<length seen" using c len by simp_all
  have init: "mop_dempty (wpair_assn TYPE('l)) TYPE('l) \<le> vspec Kq (\<lambda>r. r=[]) 1"
    by (rule spec_oneK[OF _ Kvs_ops(6)]) (simp add: mop_dempty_def)
  have start: "ins (0,c) q \<le> vspec Kq (\<lambda>r. Q r {#(0,c)#} 1) R"
    using vsqueue[OF put[OF empty zero c room]] by simp
  have budget: "1+(1+(R+(1+(vsrate * (1+2*b+1) + (2*b+2)*R)))) \<le> vsprice R b"
    by (simp add: vsprice_def algebra_simps)
  show ?thesis unfolding vsball_def
    apply (rule spec_moreK[OF _ budget])
    apply (rule spec_bindK[OF vsupd[OF idx(1)]], hypsubst)
    apply (rule spec_bindK[OF vsupd[OF idx(2)]], hypsubst)
    apply (rule spec_bindK[OF start])
    apply (rule spec_bindK[OF init], hypsubst)
    apply (rule spec_bindK[OF vsloop_spec[OF space vsstart[OF len old]]], assumption)
    by (rule vsfinish, assumption)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms vsearch.vsball_spec vsprice_bound wfR2_Kvs})
  then () else error "Unexpected oracle in the minimum queue search"
\<close>

end
