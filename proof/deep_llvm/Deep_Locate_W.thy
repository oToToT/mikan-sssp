section \<open>From saved centers to the next restart decision\<close>
theory Deep_Locate_W
  imports Deep_Seek_W Deep_Replay_W "Mikan_Deep_RAM.Deep_Seek_Bill"
begin

text \<open>The array marking the parent survives the search. The division
  borrows the graph and uses its own two scratch mark arrays. Passing
  the graph once makes this separation explicit in the LLVM triple.\<close>

type_synonym wide_sizes = "nat \<times> nat \<times> nat"
abbreviation "wide_sizes_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"

definition wlocate_replay :: "'l::len2 itself \<Rightarrow> seek_config \<Rightarrow> wide_sizes \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wwide_table \<Rightarrow> (wreplay_result,ecost) nrest" where
  "wlocate_replay TY cfg sizes base num Ps np a cs = (case (cfg,sizes) of
    (((_,_,(_,ms,bt),(_,L,_,N),(g,_,_,_,_)),M,fuel,D,_,_),(n,den,peel)) \<Rightarrow>
      wwide_replay TY N ms bt L M g n D den peel fuel base num Ps np a cs)"

sepref_register "wlocate_replay TYPE('l::len2)"

sepref_def wlocate_replay_impl is "uncurry7 (PR_CONST (wlocate_replay TYPE('l::len2)))"
  :: "(seek_config_assn TYPE('l))\<^sup>k *\<^sub>a (wide_sizes_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d
    *\<^sub>a (wwide_table_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wreplay_assn TYPE('l)"
  unfolding PR_CONST_def wlocate_replay_def
  by sepref

type_synonym located = "seek_ws seek_out \<times> bool list \<times> wwide_table \<times> wwide_output"

abbreviation "located_assn TY \<equiv> ws_out_assn TY \<times>\<^sub>a array_assn bool1_assn
     \<times>\<^sub>a wwide_table_assn TY \<times>\<^sub>a wwide_output_assn TY"

definition wlocate :: "'l::len2 itself \<Rightarrow> wide_sizes \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
     bool list \<Rightarrow> wwide_table \<Rightarrow> seek_ws \<Rightarrow> (located,ecost) nrest" where
  "wlocate TY sizes d base num Ps np a cs m = (case m of (cfg,W) \<Rightarrow> doN {
     (vs,v,a,cs,rs) \<leftarrow> wlocate_replay TY cfg sizes base num Ps np a cs;
     z \<leftarrow> wseek TY (vs,d,0,0,cfg,W);
     RETURN (z,a,cs,rs) })"

sepref_register "wseek TYPE('l::len2)" "wlocate TYPE('l::len2)"

lemmas [sepref_fr_rules] = wseek_refine

sepref_def wlocate_impl is "uncurry8 (PR_CONST (wlocate TYPE('l::len2)))"
  :: "(wide_sizes_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d
    *\<^sub>a (wwide_table_assn TYPE('l))\<^sup>d *\<^sub>a (seek_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a located_assn TYPE('l)"
  unfolding PR_CONST_def wlocate_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Klocate :: "(char list,nat) acost" where
  "Klocate = Kwide_replay + Kseek"

lemma wfR2_Klocate: "wfR2 Klocate"
  unfolding Klocate_def using wfR2_Kwide_replay wfR2_Kseek by simp

lemma attempt_charge_add:
  "attempt_charge n attempt (\<lambda>cs. F cs + G cs) cs =
     attempt_charge n attempt F cs + attempt_charge n attempt G cs"
  by (induction n arbitrary: cs) (simp_all add: add_ac split: sum.splits)

context candidate_attempt
begin

abbreviation "locate_sizes \<equiv> (wide_count,wide_den,wide_peel)"
abbreviation "locate_cfg \<equiv> seek_cfg (G.vol P) (2^(2^e))"
abbreviation "locate_state \<equiv> seek_state (G.vol P) (2^(2^e))"
abbreviation "locate_allowance cs \<equiv> replay_units cs + seek_credits cs"
abbreviation "proposed cs \<equiv> case computed_division P (2^e) (attempt_region cs) of
    Inl (Z,u) \<Rightarrow> Some u | Inr fs \<Rightarrow> None"

definition locate_answer where
  "locate_answer cs xs base a B W z \<longleftrightarrow>
    replay_answer cs xs base a (sorted_list_of_set (attempt_region cs),G.vol (attempt_region cs),snd z) \<and>
    (\<exists>Y. seek_rel locate_state (fst z) (proposed cs,Y) \<and>
       rws_ok Y \<and> wmag B (xws Y) \<and> ep (xws Y) \<le> ep (xws W) + seek_bound (2^e) (attempt_region cs))"

theorem wlocate_bound:
  assumes cs: "attempt_centers_ok cs" and good: "list_all2 saved_ok cs (map wsaved_abs xs)"
    and ps: "sorted_wrt (<) Ps" "set Ps = P"
    and init: "length a = N" "marked a = P"
    and ml: "length mass = N" and C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and bt: "Tm < length btab"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and size: "base + length xs < max_snat LENGTH('l)"
    and W: "rws_ok W" "wmag B (xws W)" and R: "locate_state (locate_cfg,wm) W"
    and budget: "ep (xws W) + seek_bound (2^e) (attempt_region cs) \<le> B"
  shows "wlocate TYPE('l) locate_sizes d base (length xs) Ps (length Ps) a
     (replicate base None @ map Some xs) (locate_cfg,wm) \<le>
     SPECT (emb (locate_answer cs xs base a B W) (lift_acost (locate_allowance cs *m Klocate)))"
proof -
  have K: "Kwide_replay \<le> Klocate" "Kseek \<le> Klocate"
    unfolding Klocate_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  note pass = spec_weaken[OF wwide_replay_bound[OF good ps init ml C large bt fit(1) size]
      costmult_mono_right[OF K(1)]]
  let ?A = "attempt_region cs"
  let ?vs = "sorted_list_of_set ?A"
  let ?p = "rseek (Suc (8 * 2^e)) (G.vol P) (2^(2^e)) None ?vs d W"
  have sub: "?A \<subseteq> P" by (rule attempt_region_sub[OF cs])
  have fin: "finite ?A" by (rule finite_subset[OF sub G.finite_sub[OF P(1)]])
  have vs: "sorted_wrt (<) ?vs" "set ?vs = ?A" by (simp_all add: fin strict_sorted_iff)
  note search = wseek_bound[where depth_bits="2^e", OF P(1,3) C fit bt ml sub vs W R budget]
  note seek = spec_weaken[OF search(1) costmult_mono_right[OF K(2)]]
  note ok = search(2)[unfolded seek_safe_def, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note price = rseek_result(3)[where depth_bits="2^e", OF P(1,3) sub vs W(1)]
  note Y = ok[THEN conjunct1] order_trans[OF ok[THEN conjunct2] add_left_mono[OF price, of "ep (xws W)"]]
  show ?thesis
    unfolding wlocate_def wlocate_replay_def prod.case
    apply (rule spec_bindK[OF pass])
    subgoal for y
    proof -
      assume p: "replay_answer cs xs base a y"
      obtain rs where y: "y = (?vs,G.vol ?A,a,replicate base None @ map Some xs,map Some rs)"
        using p unfolding replay_answer_def by blast
      show ?thesis
        unfolding y prod.case
        apply (rule spec_bindK[where b=0, OF seek, unfolded add_0_right])
        apply (rule spec_retK)
        unfolding locate_answer_def fst_conv snd_conv
        apply (rule conjI[OF p[unfolded y]])
        apply (rule exI[where x="snd (tval ?p)"])
        by (intro conjI search(3) Y, assumption)
    qed
    done
qed

text \<open>The unsuccessful division case only needs the vertex.
  The set Z is a witness for the correctness proof and never has to
  be copied into the table of saved centers.\<close>

lemma locate_cases:
  assumes cs: "attempt_centers_ok cs" and ans: "locate_answer cs xs base a B W ((seen,s,m),rest)"
  shows "seen \<Longrightarrow> s \<in> P \<and> (\<exists>Z. computed_division P (2^e) (attempt_region cs) = Inl (Z,s))"
    "\<not>seen \<Longrightarrow> \<exists>nd fs. deep_attempt cs = Inr (Inr (nd,attempt_region cs,fs)) \<and>
       computed_division P (2^e) (attempt_region cs) = Inr fs"
proof -
  let ?A = "attempt_region cs"
  have hit: "proposed cs = seek_answer seen s"
    using ans unfolding locate_answer_def seek_rel_def fst_conv prod.case by blast
  have sub: "?A \<subseteq> P" by (rule attempt_region_sub[OF cs])
  show "seen \<Longrightarrow> s \<in> P \<and> (\<exists>Z. computed_division P (2^e) ?A = Inl (Z,s))"
    using hit sub computed_division_post[where depth_bits="2^e", OF P(1,3) sub]
    by (cases "computed_division P (2^e) ?A") (auto split: prod.splits)
  show "\<not>seen \<Longrightarrow> \<exists>nd fs. deep_attempt cs = Inr (Inr (nd,?A,fs)) \<and>
      computed_division P (2^e) ?A = Inr fs"
    using hit unfolding deep_attempt_def Let_def
    by (cases "computed_division P (2^e) ?A") (auto split: prod.splits)
qed

theorem locate_rate:
  assumes large: "6 \<le> b" "e = deep_exponent b" and active: "((2::nat)^b)^4 \<le> G.vol P"
  shows "attempt_charge (2^(2^e)) deep_attempt (\<lambda>cs. real (locate_allowance cs)) []
    \<le> 63 * real (G.vol P) * real (((2::nat)^b)^4) / (real b ^ 2 * real ((2::nat)^e) ^ 4)
      + 49152 * real SH * real (G.vol P) * real (((2::nat)^b)^4) / (real b * real ((2::nat)^e))"
proof -
  have expand: "real (locate_allowance cs) = real (replay_units cs) + real (seek_credits cs)" for cs
    by (rule of_nat_add)
  show ?thesis unfolding expand
    by (subst attempt_charge_add, rule add_mono[OF replay_rate[OF large active] seek_rate[OF large]])
qed

lemmas wlocate_llvm =
  llvm_costed_refinement[OF wlocate_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wlocate_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.wlocate_llvm candidate_attempt.locate_cases
      candidate_attempt.locate_rate wfR2_Klocate})
  then () else error "Unexpected oracle in the search from saved centers"
\<close>

end
