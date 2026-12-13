section \<open>Timed heavy construction on either grid\<close>
theory Thin_Records_W
  imports Thin_Records "Mikan_Batch_Grids.Capped_Plan"
begin
hide_const (open) Correctness.cost

text \<open>The word procedure @{const whsets} takes its width and block
  count as arguments. This wrapper unpacks the heavy configuration and
  releases the two trace buffers after extracting the node.\<close>

definition wthin_end :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> grid_config \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> (wnode \<times> nat list \<times> nat list,ecost) nrest" where
  "wthin_end TY mass D d cfg Ps np T pts qts pa qa = (case cfg of (g,h,hs,w) \<Rightarrow> doN {
     result \<leftarrow> whsets TY mass D d g h hs w Ps np T pts qts pa qa;
     wforget pts;
     wforget qts;
     RETURN result })"

sepref_register "wthin_end TYPE('l::len2)"

sepref_def wthin_end_impl is "uncurry10 (PR_CONST (wthin_end TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (grid_config_assn TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a wnode_assn TYPE('l) \<times>\<^sub>a array_assn (snat_assn' TYPE('l)) \<times>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def wthin_end_def by sepref_solver

abbreviation "Kthin \<equiv> Khs + cost ''if'' 1"
lemma wfR2_Kthin: "wfR2 Kthin" by (simp add: wfR2_Khs)

context band_csr
begin

lemma thin_capacity:
  assumes d: "distinct vs" and v: "set vs = P" and P: "P \<subseteq> V"
  shows "length vs \<le> G.vol P"
proof -
  have eq: "length vs = card P" using d v distinct_card[OF d] by simp
  have z: "P \<subseteq> {..<N}" using region P by blast
  have pos: "x < N \<Longrightarrow> 1 \<le> mass!x" for x using degree[of x True] by simp
  have "length vs = (\<Sum>v\<in>P. 1::nat)" using eq by simp
  also have "\<dots> \<le> G.vol P" unfolding G.vol_def by (rule sum_mono) (rule pos, use z in blast)
  finally show ?thesis .
qed

lemma thin_trace_size:
  assumes U: "U \<subseteq> V" and tr: "thin_trace U S out (map hrec pts)"
  shows "length (map hrec pts) \<le> G.vol U" "vol_pts mass (map hrec pts) \<le> G.vol U"
    "\<forall>x\<in>set pts. snd x < N"
proof -
  let ?ps = "map hrec pts"
  let ?vs = "map snd ?ps"
  have d: "distinct ?vs" and sub: "set ?vs \<subseteq> U" using tr unfolding thin_trace_def by blast+
  note V = subset_trans[OF sub U]
  note bound = G.vol_mono[OF sub U]
  show "length ?ps \<le> G.vol U" using thin_capacity[OF d refl V] bound by simp
  have eq: "vol_pts mass ?ps = G.vol (set ?vs)"
    using sum_list_distinct_conv_sum_set[OF d, of "(!) mass"] unfolding vol_pts_def G.vol_def
    by (simp add: case_prod_unfold comp_def)
  show "vol_pts mass ?ps \<le> G.vol U" unfolding eq by (rule bound)
  show "\<forall>x\<in>set pts. snd x < N"
  proof
    fix x assume x: "x \<in> set pts"
    have "snd (hrec x) \<in> set ?vs" unfolding set_map by (rule imageI, rule imageI, rule x)
    then have "snd (hrec x) \<in> V" using V by blast
    then show "snd x < N" using region by (auto simp: hrec_def)
  qed
qed

end

context thin_grid
begin

text \<open>The number of shells is unchanged. Both output round counts
  are bounded by 128 times that number, because each block has at least
  four shells.\<close>

lemma thin_fit:
  assumes H: "D \<le> H" "128*B.hS \<le> H"
    and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
  shows "D * (B.hS + B.hS) < max_snat LENGTH('l)" "B.hS + B.hS < max_snat LENGTH('l)"
    "512 < max_snat LENGTH('l)" "4*width < max_snat LENGTH('l)"
    "128 * B.hS < max_snat LENGTH('l)" "512 * blocks < max_snat LENGTH('l)"
proof -
  let ?M = "max_snat LENGTH('l)"
  have sum: "B.hS + B.hS \<le> H" using H(2) by arith
  show "D * (B.hS + B.hS) < ?M" by (rule cube_fit(2)[OF fit H(1) sum])
  have "4*width * 1 \<le> 4*width*blocks" by (rule mult_le_mono2) (use hp in arith)
  then have w: "4*width \<le> B.hS" unfolding length by simp
  have "4*1*blocks \<le> 4*width*blocks" by (intro mult_le_mono1 mult_le_mono2) (use wp in arith)
  then have h: "4*blocks \<le> B.hS" unfolding length by simp
  show "B.hS+B.hS < ?M" "512 < ?M" "4*width < ?M" "128*B.hS < ?M" "512*blocks < ?M"
    using cube_fit(1)[OF fit] w h H(2) hp by arith+
qed

definition thin_result_at where
  "thin_result_at radius Ps P S pa qa x \<longleftrightarrow> wnode_full (fst x) \<and>
    nabs (fst (hab Ps x)) = thin_at radius P S \<and> nsorted (fst (hab Ps x)) \<and> snd x = (pa,qa)"

abbreviation "thin_result \<equiv> thin_result_at peel"

theorem whsets_thin:
  assumes narrow: "radius \<le> peel"
    and P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P S ori D)"
    and tr: "thin_trace P S True (map hrec pts)" "thin_trace P S False (map hrec qts)"
    and m: "length mass = N"
    and pa: "length pa = N" "\<forall>v<N. pa!v = 0" and qa: "length qa = N" "\<forall>v<N. qa!v = 0"
    and H: "G.vol P \<le> H" "D \<le> H" "128*B.hS \<le> H"
    and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
  shows "whsets TYPE('l) mass D d width blocks B.hS radius Ps (length Ps) (G.vol P) pts qts pa qa \<le>
     SPECT (emb (thin_result_at radius Ps P S pa qa) (lift_acost ((316 * G.vol P + 280) *m Kthin)))"
proof -
  let ?M = "max_snat LENGTH('l)"
  note F = cube_fit[OF fit]
  have HM: "H < ?M" using F(1) by arith
  have distinct: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  note np = thin_capacity[OF distinct Ps(2) P]
  have f: "length Ps + length Ps + 1 < ?M" using F(3) np H(1) by arith
  have pos: "1 \<le> width" "1 \<le> blocks" using wp hp by arith+
  note a = thin_trace_size[OF P tr(1)]
  note b = thin_trace_size[OF P tr(2)]
  have v: "\<forall>z\<in>set pts. snd z < length mass" "\<forall>z\<in>set qts. snd z < length mass"
      "\<forall>z\<in>set pts. snd z < length pa" "\<forall>z\<in>set qts. snd z < length qa"
    using a(3) b(3) by (simp_all add: m pa(1) qa(1))
  have VP: "\<forall>z\<in>set Ps. z < length pa \<and> z < length qa" unfolding pa(1) qa(1) Ps(2) using P region by blast
  have fit_radius: "radius \<le> D" using narrow by (rule order_trans) simp
  note W = whsets_full_simr[where T="G.vol P", OF refl refl v(1,2) order_trans[OF a(1) H(1)] order_trans[OF a(2) H(1)]
    order_trans[OF b(1) H(1)] order_trans[OF b(2) H(1)] HM thin_fit[OF H(2,3) fit] fit_radius length pos v(3,4) refl f VP Khs_parts Run.peel_widths_axioms]
  note r = record_node_spec[OF narrow P Ps big tr pa qa]
  have lim: "68*length Ps + 124*length (map hrec pts) + 124*length (map hrec qts) + 280 \<le> 316*G.vol P + 280"
    using np a(1) b(1) by arith
  have snd: "snd (hab Ps x) = snd x" for x by (simp only: hab_def case_prod_unfold snd_conv prod.collapse)
  show ?thesis
    apply (rule spec_postK[OF spec_moreK[OF W[unfolded simr_def] order_trans[OF r(4) lim]]])
    subgoal premises h for x
      using r(1-3)[unfolded conjunct1[OF h] snd] conjunct2[OF h] unfolding thin_result_at_def by blast
    done
qed

theorem wthin_end_spec:
  assumes narrow: "radius \<le> peel"
    and P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P S ori D)"
    and tr: "thin_trace P S True (map hrec pts)" "thin_trace P S False (map hrec qts)"
    and m: "length mass = N"
    and pa: "length pa = N" "\<forall>v<N. pa!v = 0" and qa: "length qa = N" "\<forall>v<N. qa!v = 0"
    and H: "G.vol P \<le> H" "D \<le> H" "128*B.hS \<le> H"
    and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
  shows "wthin_end TYPE('l) mass D d (width,blocks,4*width*blocks,radius) Ps (length Ps) (G.vol P) pts qts pa qa \<le>
     SPECT (emb (thin_result_at radius Ps P S pa qa) (lift_acost ((316 * G.vol P + 280) *m Kthin)))"
proof -
  note h = whsets_thin[OF narrow P Ps big tr m pa qa H fit]
  show ?thesis unfolding wthin_end_def prod.case wforget_ret nres_bind_left_identity
    by (simp only: f_nres_bind_right_identity nres_bind_right_identity length[symmetric], rule h)
qed

lemmas whsets_thin_llvm =
  llvm_costed_refinement[OF whsets_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] whsets_thin]
lemmas wthin_end_llvm =
  llvm_costed_refinement[OF wthin_end_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wthin_end_spec]

end

context band_ram
begin

lemma thin_parameters:
  assumes P: "P \<subseteq> V" and H: "bconst H"
  shows "G.vol P \<le> H" "D \<le> H" "128*B.hS \<le> H"
proof -
  show "G.vol P \<le> H" by (rule bconst_T1[OF H order_trans[OF G.vol_mono[OF P subset_refl] Tm]])
  show "D \<le> H" "128*B.hS \<le> H" using bconst_facts(1,6)[OF H] by arith+
qed

theorem wthin_local_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P S ori D)"
    and tr: "thin_trace P S True (map hrec pts)" "thin_trace P S False (map hrec qts)"
    and m: "length mass = N"
    and scratch: "zeroed pa" "zeroed qa" and H: "bconst H"
    and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
  shows "wthin_end TYPE('l) mass D d (grid_words D Gr.G0 Gr.H0) Ps (length Ps) (G.vol P) pts qts pa qa \<le>
     SPECT (emb (Inner.thin_result Ps P S pa qa) (lift_acost ((316 * G.vol P + 280) *m Kthin)))"
  by (rule Inner.wthin_end_spec[OF order_refl P Ps big tr m _ _ _ _ thin_parameters[OF P H] fit])
     (use scratch in \<open>simp_all add: zeroed_def\<close>)

theorem wthin_clipped_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P S ori D)"
    and tr: "thin_trace P S True (map hrec pts)" "thin_trace P S False (map hrec qts)"
    and m: "length mass = N"
    and scratch: "zeroed pa" "zeroed qa" and H: "bconst H"
    and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
  shows "wthin_end TYPE('l) mass D d (Gr.G0,Gr.H0,4*Gr.G0*Gr.H0,cap_peel) Ps (length Ps) (G.vol P) pts qts pa qa \<le>
     SPECT (emb (Inner.thin_result_at cap_peel Ps P S pa qa) (lift_acost ((316 * G.vol P + 280) *m Kthin)))"
  by (rule Inner.wthin_end_spec[OF cap_width(3) P Ps big tr m _ _ _ _ thin_parameters[OF P H] fit])
     (use scratch in \<open>simp_all add: zeroed_def\<close>)

theorem wthin_wide_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P S ori D)"
    and tr: "thin_trace P S True (map hrec pts)" "thin_trace P S False (map hrec qts)"
    and m: "length mass = N"
    and scratch: "zeroed pa" "zeroed qa" and H: "bconst H"
    and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
  shows "wthin_end TYPE('l) mass D d (grid_words D Gr.Go Gr.He) Ps (length Ps) (G.vol P) pts qts pa qa \<le>
     SPECT (emb (Wide.thin_result Ps P S pa qa) (lift_acost ((316 * G.vol P + 280) *m Kthin)))"
  by (rule Wide.wthin_end_spec[OF order_refl P Ps big tr m _ _ _ _ thin_parameters[OF P H] fit])
     (use scratch in \<open>simp_all add: zeroed_def\<close>)

lemmas wthin_local_llvm =
  llvm_costed_refinement[OF wthin_end_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wthin_local_spec]
lemmas wthin_clipped_llvm =
  llvm_costed_refinement[OF wthin_end_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wthin_clipped_spec]
lemmas wthin_wide_llvm =
  llvm_costed_refinement[OF wthin_end_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wthin_wide_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wthin_local_llvm wthin_wide_llvm wthin_clipped_llvm thin_grid.whsets_thin_llvm
      thin_from_local thin_from_seed wfR2_Kthin}) then () else error "Unexpected oracle in heavy construction"
\<close>

end
end
