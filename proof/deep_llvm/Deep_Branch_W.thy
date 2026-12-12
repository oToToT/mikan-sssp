section \<open>The tagged split in LLVM\<close>
theory Deep_Branch_W
  imports "Mikan_LLVM.Mikan_W" "Mikan_Deep_RAM.Deep_Branch"
begin

text \<open>The first two words are the flag and center returned by the
  collector. Only flag 2 denotes a center. Pass the workspace and owned
  arrays to the usual layout routine.\<close>

definition wbranch :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wrws \<Rightarrow> (nat \<times> nat \<times> wsized_node \<times> wrws, ecost) nrest" where
  "wbranch TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D d g h hs bS gridW bN n Ps np x =
   (case x of (ua, wa, pa, qa, bk, ws) \<Rightarrow> doN {
     T \<leftarrow> wsum TY mass Ps np;
     ua \<leftarrow> wmark TY Ps np True ua;
     wa \<leftarrow> wmark TY Ps np True wa;
     cs \<leftarrow> mop_oarray_new np;
     (fk, sc, cs, k, ua, wa, ws) \<leftarrow> wcollect TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T n Ps np (ua, wa, T, T, ws, cs);
     z \<leftarrow> wshape_tail_sized TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs bS gridW bN Ps np pa qa bk (fk,sc,cs,k,ua,wa,ws);
     RETURN (fk,sc,z) })"

sepref_register "wbranch TYPE('l::len2)"

lemma wbranch_split:
  "wbranch TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D d g h hs bS gridW bN n Ps np (ua, wa, pa, qa, bk, ws) = doN {
     T \<leftarrow> wsum TY mass Ps np;
     ua \<leftarrow> wmark TY Ps np True ua;
     wa \<leftarrow> wmark TY Ps np True wa;
     cs \<leftarrow> mop_oarray_new np;
     x \<leftarrow> wcollect TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T n Ps np (ua, wa, T, T, ws, cs);
     z \<leftarrow> wshape_tail_sized TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs bS gridW bN Ps np pa qa bk x;
     RETURN (fst x,fst (snd x),z) }"
  unfolding wbranch_def prod.case case_prod_beta fst_conv snd_conv prod.collapse by (rule refl)

context band_ram
begin

definition branch_rel where
  "branch_rel K Ps m x \<longleftrightarrow>
    fst x = (if fst m = 2 then Some (fst (snd m)) else None) \<and>
    shrel_full_sized K Ps (snd (snd m)) (snd x)"

theorem wbranch_simr:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and ok: "rws_ok (ua, wa, pa, qa, bk, ws)" and wsm: "wsr RK.K wm ws"
    and wm: "wmag B ws" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and bud: "ep ws + ttime (rshape Ps (ua, wa, pa, qa, bk, ws)) \<le> B"
  shows "simr (branch_rel RK.K Ps) Kshape_sized (rbranch Ps (ua, wa, pa, qa, bk, ws))
    (wbranch TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False)
      cst mass btab L b D d B.bG B.bH B.hS B.bS B.lw B.bN N Ps (length Ps)
      (ua, wa, pa, qa, map Some bk, wm))"
  unfolding simr_def branch_parts Let_def wbranch_split
  apply (rule wshape_report[OF P Ps ok wsm wm C fit bt ml bud, where pack="\<lambda>f s z. (f,s,z)"])
  by (simp add: branch_rel_def rcab_def)

end

sepref_def wbranch_impl is "uncurry24 (PR_CONST (wbranch TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wrws_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wbranch_def
  by sepref_solver

context band_ram
begin

lemmas wbranch_llvm = llvm_costed_refinement[OF
  wbranch_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wbranch_simr[unfolded simr_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wbranch_llvm})
  then () else error "Unexpected oracle in the tagged split"
\<close>

end
