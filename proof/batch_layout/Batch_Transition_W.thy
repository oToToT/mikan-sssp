section \<open>A timed transition between divisions\<close>
theory Batch_Transition_W
  imports Batch_Resolve_W
begin

type_synonym wbatch_config = "(nat \<times> nat list \<times> nat list \<times> nat list \<times> int list \<times> nat list \<times> nat list)
  \<times> seed_params \<times> (nat \<times> nat \<times> nat list \<times> nat \<times> nat) \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat"
abbreviation "wbatch_config_assn TY \<equiv>
  (wbcw TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a array_assn (sint_assn' TY) \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY)
   \<times>\<^sub>a seed_params_assn TY \<times>\<^sub>a (wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY)
   \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"

type_synonym wbatch_env = "wcollected \<times> wauxiliary"
abbreviation "wbatch_env_assn TY \<equiv> wcollected_assn TY \<times>\<^sub>a wauxiliary_assn TY"

definition wtransition :: "'l::len2 itself \<Rightarrow> wbatch_config \<Rightarrow> wflat_vertices \<Rightarrow> wsized_node \<Rightarrow>
  nat list \<Rightarrow> nat list \<Rightarrow> wbatch_env \<Rightarrow> (wresolved \<times> wbatch_env,ecost) nrest" where
  "wtransition TY cfg vs x pa qa env = (case cfg of
    ((r,lt,e1,e2,cst,ms,bt),params,(N,g,mass,tau,M),D,d,h,j,hs) \<Rightarrow>
    case env of ((a,A,ls,rs),aux) \<Rightarrow> doN {
      (ok,x,((ua,T,ls,rs),s),aux) \<leftarrow>
         wnode_stage TY r lt e1 e2 cst ms bt params N g mass tau M A x (a,A,ls,rs) aux;
      z \<leftarrow> wresolve TY mass D d h j hs vs ua T ok x s pa qa;
      RETURN (z,(ua,T,ls,rs),aux) })"

sepref_register "wtransition TYPE('l::len2)"

sepref_def wtransition_impl is "uncurry5 (PR_CONST (wtransition TYPE('l::len2)))"
  :: "(wbatch_config_assn TYPE('l))\<^sup>k *\<^sub>a (wflat_vertices_assn TYPE('l))\<^sup>d
    *\<^sub>a (wsized_node_assn TYPE('l))\<^sup>d *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a (wbcv TYPE('l))\<^sup>d
    *\<^sub>a (wbatch_env_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wresolved_assn TYPE('l) \<times>\<^sub>a wbatch_env_assn TYPE('l)"
  unfolding PR_CONST_def wtransition_def by sepref_solver


definition Ktransition :: "(char list,nat) acost" where "Ktransition = Kstage + Kresolve"
lemma wfR2_Ktransition: "wfR2 Ktransition" by (simp add: Ktransition_def wfR2_Kstage wfR2_Kresolve)
lemma transition_parts: "Kstage \<le> Ktransition" "Kresolve \<le> Ktransition"
  unfolding Ktransition_def by (rule acost_le_add_nat, rule acost_le_add_left)

context band_ram
begin

abbreviation "batch_cfg X \<equiv> ((r,ltb,eid_ext True,eid_ext False,cst@[0],mass@[0,0],btab),
    visit_params X,(N,batch_w e_pass,mass,2^e_pass,G.vol X),D,d,B.bG,B.bH,B.hS)"
abbreviation "transition_limit A \<equiv> stage_limit A + resolve_limit A"

definition pass_env where
  "pass_env n X A old t env \<longleftrightarrow>
     (\<exists>ts. stored_history A (pass_cuts X e_pass A) ts (after_pass X A) \<and>
        length ts \<le> length (exact_targets X A) \<and> collected n (after_pass X A) (old@ts) (fst env))
     \<and> auxiliary_ok (t + 18*G.vol A) (snd env)"

definition transition_ok where
  "transition_ok n X A old t z \<longleftrightarrow> resolved_ok X A (fst z) \<and> pass_env n X A old t (snd z)"

lemma batch_resolve_fit:
  assumes fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)"
    and clk: "t + 18*G.vol A \<le> B"
  shows "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l)" "8*G.vol A+2 < max_snat LENGTH('l)"
proof -
  show f: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l)"
    by (rule le_less_trans[OF _ fit]) (intro mult_le_mono; arith)
  show "8*G.vol A+2 < max_snat LENGTH('l)" using cube_fit(1)[OF f] clk by arith
qed

lemma pass_finish:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e_pass"
    and ps: "sorted_wrt (<) Ps" "set Ps = A" and nd: "at_division Ps X A x"
    and m: "length mass = N" and scratch: "zeroed pa" "zeroed qa"
    and C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
      "8*G.vol A+2 < max_snat LENGTH('l)"
    and res: "node_stage_ok x n X A old t (ok,x',((ua,T,ls,rs),s),aux)"
  shows "doN {
      z \<leftarrow> wresolve TYPE('l) mass D d B.bG B.bH B.hS (length Ps,Ps) ua T ok x' s pa qa;
      RETURN (z,(ua,T,ls,rs),aux) } \<le>
    SPECT (emb (transition_ok n X A old t) (lift_acost (resolve_limit A *m Ktransition)))"
proof -
  let ?U = "after_pass X A"
  let ?y = "(ua,T,ls,rs)"
  have eq: "ok = accepts X e_pass A" "x' = x"
    and post: "pass_result n X A old t ((?y,s),aux)"
    using res unfolding node_stage_ok_def fst_conv snd_conv by blast+
  have stop: "stop_ok ?U (pass_end X e_pass A) s" and env: "pass_env n X A old t (?y,aux)"
    using post unfolding pass_result_def pass_env_def fst_conv snd_conv by blast+
  obtain ts where h: "stored_history A (pass_cuts X e_pass A) ts ?U" "collected n ?U (old@ts) ?y"
    using env unfolding pass_env_def fst_conv by blast
  have mask: "wide_mask ?U ua" and T: "T = G.vol ?U" using h(2) unfolding collected_def prod.case by blast+
  note r = resolve_bound[OF X inv A M e ps nd history_size(2)[OF h(1)] mask stop m scratch C fit]
  show ?thesis unfolding eq T
    by (rule spec_bindK[where b=0, OF spec_weaken[OF r costmult_mono_right[OF transition_parts(2)]],
        unfolded add_0_right], rule spec_retK) (simp add: transition_ok_def env[unfolded T])
qed

theorem transition_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and on: "(2::nat)^(2*2^e_pass) \<le> G.vol X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab"
    and ps: "sorted_wrt (<) Ps" "set Ps = A" and nd: "at_division Ps X A x"
    and scratch: "zeroed pa" "zeroed qa"
    and space: "length old + length (exact_targets X A) \<le> n"
    and st: "collected n A old (fst env)" and aux: "auxiliary_ok t (snd env)"
    and C: "bconst B" and clk: "t + 18*G.vol A \<le> B"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
      "n < max_snat LENGTH('l)"
  shows "wtransition TYPE('l) (batch_cfg X) (length Ps,Ps) x pa qa env \<le>
    SPECT (emb (transition_ok n X A old t) (lift_acost (transition_limit A *m Ktransition)))"
proof -
  have M: "0 < G.vol X" by (rule less_le_trans[OF _ on]) simp
  have e: "2 \<le> (2::nat)^e_pass"
    using power_increasing[OF batch_exponent_choice(1)[OF b], of "2::nat"] by simp
  obtain a T ls rs m where env: "env = ((a,T,ls,rs),m)"
    by (cases env, cases "fst env" rule: prod_cases4) auto
  have T: "T = G.vol A" using st unfolding env fst_conv collected_def prod.case by blast
  note stage = node_stage_bound[OF X inv A on b data nd space st aux C clk fit, unfolded env fst_conv snd_conv T]
  note res = pass_finish[OF X inv A M e ps nd data(1) scratch C batch_resolve_fit[OF fit(1) clk]]
  show ?thesis unfolding wtransition_def env T prod.case
    apply (rule spec_bindK[OF spec_weaken[OF stage costmult_mono_right[OF transition_parts(1)]]])
    subgoal premises h for z
    proof -
      obtain ok nd y s aux where z: "z = (ok,nd,(y,s),aux)"
        by (metis prod.collapse)
      obtain ua u ls rs where y: "y = (ua,u,ls,rs)" by (cases y rule: prod_cases4) auto
      show ?thesis unfolding z y prod.case by (rule res[OF h[unfolded z y]])
    qed
    done
qed

lemmas wtransition_llvm =
  llvm_costed_refinement[OF wtransition_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] transition_bound]

end


context band_ram
begin

theorem all_transition_limits:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  shows "sum_list (map transition_limit (pass_list X e_pass)) \<le>
    (2*seed_rate+473) * (4*G.vol X) + 321 * Suc (3*e_pass)"
proof -
  have total: "sum_list (map transition_limit As) =
    (2*seed_rate+473) * sum_list (map G.vol As) + 321 * length As" for As
  proof (induction As)
    case Nil show ?case by simp
  next
    case (Cons a As)
    show ?case unfolding list.map sum_list.Cons length_Cons Cons.IH
      by (simp only: distrib_left mult_Suc_right distrib_right; arith)
  qed
  show ?thesis unfolding total by (intro add_le_mono mult_le_mono2 batch_divisions(2,3)[OF X inv])
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wtransition_llvm band_ram.all_transition_limits wfR2_Ktransition})
  then () else error "Unexpected oracle in the timed transition"
\<close>

end
