section \<open>Timed construction of the seeded heavy node\<close>
theory Batch_Heavy_W
  imports Batch_Heavy_View
begin

definition wseed_end :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> (wnode \<times> nat list \<times> nat list,ecost) nrest" where
  "wseed_end TY mass D d g h hs Ps np T pts qts pa qa = doN {
     result \<leftarrow> whsets TY mass D d g h hs Ps np T pts qts pa qa;
     wforget pts;
     wforget qts;
     RETURN result }"

sepref_register "wseed_end TYPE('l::len2)"

sepref_def wseed_end_impl is "uncurry12 (PR_CONST (wseed_end TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a wnode_assn TYPE('l) \<times>\<^sub>a array_assn (snat_assn' TYPE('l)) \<times>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def wseed_end_def by sepref_solver

abbreviation "Kseed_end \<equiv> Khs + cost ''if'' 1"
lemma wfR2_Kseed_end: "wfR2 Kseed_end" by (simp add: wfR2_Khs)

context band_ram
begin

lemma heavy_trace_size:
  assumes U: "U \<subseteq> V" and m: "length mass = N" and tr: "heavy_on U S out (map hrec pts)"
  shows "length (map hrec pts) \<le> G.vol U" "vol_pts mass (map hrec pts) \<le> G.vol U"
    "\<forall>x\<in>set pts. snd x < N"
proof -
  let ?ps = "map hrec pts"
  let ?vs = "map snd ?ps"
  have d: "distinct ?vs" and sub: "set ?vs \<subseteq> U" using tr unfolding heavy_on_def trace_on_def by blast+
  note V = subset_trans[OF sub U]
  note bound = G.vol_mono[OF sub U]
  show "length ?ps \<le> G.vol U" using target_capacity(2)[OF d refl V] bound by simp
  have eq: "vol_pts mass ?ps = G.vol (set ?vs)"
    using list_volume[where extra_mass="[]", OF d refl V m] unfolding vol_pts_def by (simp add: case_prod_unfold comp_def)
  show "vol_pts mass ?ps \<le> G.vol U" unfolding eq by (rule bound)
  show "\<forall>x\<in>set pts. snd x < N"
  proof
    fix x assume x: "x \<in> set pts"
    have "snd (hrec x) \<in> set ?vs" unfolding set_map by (rule imageI, rule imageI, rule x)
    then have "snd (hrec x) \<in> V" using V by blast
    then show "snd x < N" using region by (auto simp: hrec_def)
  qed
qed

lemma run_heavy:
  assumes U: "U \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = U"
    and tr: "heavy_on U S True (map hrec pts)" "heavy_on U S False (map hrec qts)"
    and m: "length mass = N" and scratch: "zeroed pa" "zeroed qa"
    and C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wseed_end TYPE('l) mass D d B.bG B.bH B.hS Ps (length Ps) (G.vol U) pts qts pa qa \<le>
    SPECT (emb (\<lambda>x. tval (rhsets Ps (G.vol U) (map hrec pts) (map hrec qts) pa qa) = hab Ps x \<and> wnode_full (fst x))
      (lift_acost (ttime (rhsets Ps (G.vol U) (map hrec pts) (map hrec qts) pa qa) *m Kseed_end)))"
proof -
  have vol: "G.vol U \<le> B" by (rule bconst_T1[OF C order_trans[OF G.vol_mono[OF U subset_refl] Tm]])
  have dist: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have np: "length Ps \<le> B" by (rule order_trans[OF target_capacity(2)[OF dist Ps(2) U] vol])
  let ?M = "max_snat LENGTH('l)"
  note CF = cube_fit[OF fit] and F = bconst_facts[OF C]
  have BM: "B < ?M" using CF(1) by linarith
  have f: "length Ps + length Ps + 1 < ?M" using CF(1,3) np by linarith
  have hs: "B.hS = 4 * B.bG * B.bH" by (simp add: B.hS_def)
  have g1: "1 \<le> B.bG" "1 \<le> B.bH" using B.params_pos by simp_all
  have hsB: "B.hS + B.hS \<le> B" "D \<le> B" using F(1,6) by linarith+
  have HF: "D * (B.hS + B.hS) < ?M" "B.hS + B.hS < ?M" "512 < ?M"
    "4 * B.bG < ?M" "128 * B.hS < ?M" "512 * B.bH < ?M"
  proof -
    show "D * (B.hS + B.hS) < ?M" by (rule CF(2)[OF hsB(2) hsB(1)])
    have "4 * B.bG * 1 \<le> 4 * B.bG * B.bH" using g1 by (intro mult_le_mono2) simp
    then have "4 * B.bG \<le> B.hS" using hs by simp
    then show "4 * B.bG < ?M" "B.hS + B.hS < ?M" using hsB BM by linarith+
    have "512 * 1 \<le> 512 * B.bH" using g1 by (intro mult_le_mono2) simp
    then show "512 < ?M" using F(8) BM by linarith
    show "128 * B.hS < ?M" "512 * B.bH < ?M" using F(6,8) BM by linarith+
  qed
  note a = heavy_trace_size[OF U m tr(1)]
  note b = heavy_trace_size[OF U m tr(2)]
  have v: "\<forall>z\<in>set pts. snd z < length mass" "\<forall>z\<in>set qts. snd z < length mass"
      "\<forall>z\<in>set pts. snd z < length pa" "\<forall>z\<in>set qts. snd z < length qa"
    using a(3) b(3) scratch by (simp_all add: zeroed_def m)
  have ll: "length pa = N" "length qa = N" using scratch unfolding zeroed_def by blast+
  have VP: "\<forall>z\<in>set Ps. z < length pa \<and> z < length qa" unfolding ll Ps(2) using U region by blast
  note W = whsets_full_simr[OF refl refl v(1,2) order_trans[OF a(1) vol] order_trans[OF a(2) vol]
    order_trans[OF b(1) vol] order_trans[OF b(2) vol] BM HF hs g1 v(3,4) refl f VP Khs_parts wfR2_Khs]
  note H = simr_slower[OF W rhsets_ghsets(1) rhsets_ghsets(2), unfolded simr_def]
  show ?thesis unfolding wseed_end_def wforget_ret nres_bind_left_identity
    by (simp only: f_nres_bind_right_identity nres_bind_right_identity, rule H)
qed

end

context band_ram
begin

definition seed_end_ok where
  "seed_end_ok Ps U S x \<longleftrightarrow> wnode_full (fst x) \<and>
     nabs (fst (hab Ps x)) = seed_node U S \<and> nsorted (fst (hab Ps x)) \<and>
     zeroed (fst (snd x)) \<and> zeroed (snd (snd x))"

theorem seed_end_bound:
  assumes X: "X \<subseteq> V" and U: "U \<subseteq> X" and big: "heavy_seed X U S"
    and Ps: "sorted_wrt (<) Ps" "set Ps = U"
    and stop: "stop_ok U (Some S) (True,pts,qts)"
    and m: "length mass = N" and scratch: "zeroed pa" "zeroed qa"
    and C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wseed_end TYPE('l) mass D d B.bG B.bH B.hS Ps (length Ps) (G.vol U) pts qts pa qa \<le>
    SPECT (emb (seed_end_ok Ps U S) (lift_acost ((316 * G.vol U + 280) *m Kseed_end)))"
proof -
  note UV = subset_trans[OF U X]
  have tr: "heavy_on U S True (map hrec pts)" "heavy_on U S False (map hrec qts)"
    using stop by (simp_all add: stop_ok_def)
  note r = read_heavy[OF X U big tr Ps scratch]
  note w = run_heavy[OF UV Ps tr m scratch C fit]
  have dist: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have p: "length Ps \<le> G.vol U" by (rule target_capacity(2)[OF dist Ps(2) UV])
  have lim: "68*length Ps + 124*length (map hrec pts) + 124*length (map hrec qts) + 280 \<le> 316*G.vol U + 280"
    using p heavy_trace_size(1)[OF UV m tr(1)] heavy_trace_size(1)[OF UV m tr(2)] by arith
  have snd: "snd (hab Ps x) = snd x" for x by (simp only: hab_def case_prod_unfold snd_conv prod.collapse)
  show ?thesis
    apply (rule spec_postK[OF spec_moreK[OF w order_trans[OF r(5) lim]]])
    subgoal premises h for x
      using r(1-4)[unfolded conjunct1[OF h] snd] conjunct2[OF h] unfolding seed_end_ok_def by blast
    done
qed

lemmas wseed_end_llvm =
  llvm_costed_refinement[OF wseed_end_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] seed_end_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wseed_end_llvm wfR2_Kseed_end})
  then () else error "Unexpected oracle in the seeded heavy node"
\<close>
end
