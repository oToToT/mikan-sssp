section \<open>Local search from a single centre\<close>
theory Veb_Local_W
  imports "Mikan_Batch_Vseed.Veb_Workspace"
begin

type_synonym vlocal_result = "vworkspace \<times> (nat \<times> nat) list \<times> bool \<times> nat"

abbreviation "vlocal_assn TY \<equiv> vworkspace_assn TY \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' TY"

definition wvlocal :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vworkspace \<Rightarrow> (vlocal_result,ecost) nrest" where
  "wvlocal TY z bits_key st to eid cst ua mass cap s bud W = (case W of (lab,seen,q,t) \<Rightarrow> doN {
     (lab,seen,q,pts,stop,ik) \<leftarrow> wvsball TY z bits_key st to eid cst ua mass cap t s bud lab seen q;
     j \<leftarrow> wsuc TY t;
     RETURN ((lab,seen,q,j),pts,stop,ik) })"

sepref_register "wvlocal TYPE('l::len2)"
sepref_def wvlocal_impl is "uncurry11 (PR_CONST (wvlocal TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vlocal_assn TYPE('l)"
  unfolding PR_CONST_def wvlocal_def
  by sepref_solver

context band_ram
begin

abbreviation "vq_local m t \<equiv> vworkspace_ok N (vq_sentinel N) (bits N) (vq_capacity N m) t"

definition vlocal_post :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vlocal_result \<Rightarrow> bool" where
  "vlocal_post m t out U s bud result \<longleftrightarrow> (case result of (W,pts,stop,ik) \<Rightarrow>
    vq_local m (Suc t) W \<and>
    bsearch.ball_post N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s (int (2*D))
      bud (map hrec pts) (if stop then Some (int ik) else None) \<and>
    (\<forall>z. (if stop then Some (int ik) else None) = Some z \<longrightarrow>
      bud < bsearch.layer_volume N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s z) \<and>
    length pts \<le> bud \<and> vol_pts mass (map hrec pts) \<le> bud \<and>
    distinct (map snd (map hrec pts)) \<and> set (map snd (map hrec pts)) \<subseteq> U \<and>
    sorted (map fst (map hrec pts)))"

lemma wvlocal_spec:
  assumes U: "U \<subseteq> V" and s: "s \<in> U" and ua: "marked ua = U" "length ua = N"
    and mass: "length mass = N" and T: "bits N \<le> L"
    and C: "bconst H" and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
    and m: "m \<le> H" "\<And>dir. length (to dir) \<le> m"
    and epoch: "t+1 < max_snat LENGTH('l)"
    and ok: "vq_local m t W"
  shows "wvlocal TYPE('l) (vq_sentinel N) (bits N) (st out) (to out) (eid out) cst ua mass (int (2*D)) s bud W
      \<le> vspec Kveb (vlocal_post m t out U s bud) (3722*b*(bud+1)+1)"
proof -
  have sn: "s < N" using U s region by blast
  interpret S: bsearch N "st out" "to out" "eid out" cst "\<lambda>v. v \<in> U" mass s "int (2*D)" t
    by unfold_locales (use csr sn in auto)
  obtain lab seen q where W: "W=(lab,seen,q,t)" "length lab=N" "length seen=N" "\<forall>v<N. seen!v<t"
    "vqrep (vq_sentinel N) (bits N) (vq_capacity N m) q {#} 0" by (rule vworkspace_epoch[OF ok])
  note bounds = vq_machine[OF C fit m]
  have active: "\<forall>v<N. (v \<in> U) = ua!v" using ua(1) by (auto simp: marked_def)
  have nodes: "2*N+1 < max_snat LENGTH('l)" using bounds(2) by arith
  have weights: "nat (int (2*D)) + mag cst < max_snat LENGTH('l)"
    using C cube_fit(1)[OF fit] unfolding bconst_def by (simp; arith)
  have key: "nat (int (2*D)) < vq_sentinel N" using vq_diameter(3) by (simp only: nat_int)
  have b: "0 < b" using b_pos by arith
  note search = S.wvsball_spec[OF degree ua(2) active mass nodes weights bounds(1) key
    vq_depth_at[OF T] b bounds(3) W(2-5), where B=bud]
  note advance = wsuc_simr[OF epoch Kvs_ops(11)[where Kq=Kveb], unfolded simr_def tick_simps]
  show ?thesis unfolding W(1) wvlocal_def prod.case
    apply (rule spec_bindK[OF search], assumption)
    subgoal premises res for x
    proof -
      obtain l a q' pts stop ik where x: "x = (l,a,q',pts,stop,ik)" by (cases x)
      note post = S.vworkspace_next[OF res[unfolded x]]
      have len: "length pts \<le> bud" using S.ball_post_length[OF post(2) mass_pos] by simp
      have inside: "set (map snd (map hrec pts)) \<subseteq> U" using S.post_ok[OF post(2) s] by simp
      show ?thesis unfolding x prod.case
        apply (rule spec_bindK[OF advance, where b=0, unfolded add_0_right], hypsubst)
        apply (rule spec_retK, unfold vlocal_post_def prod.case)
        apply (intro conjI post len inside)
        using post(2) unfolding S.ball_post_def vol_pts_def by blast+
    qed
    done
qed

lemmas wvlocal_llvm =
  llvm_costed_refinement[OF wvlocal_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvlocal_spec]

end

end
