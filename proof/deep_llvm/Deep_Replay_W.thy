section \<open>The sorted residual array in LLVM\<close>
theory Deep_Replay_W
  imports Deep_Pass_W "Mikan_Deep_RAM.Deep_Replay"
begin

type_synonym wreplay_result = "nat list \<times> nat \<times> bool list \<times> wwide_table \<times> wwide_output"

abbreviation "wreplay_assn TY \<equiv> vs_assn TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a array_assn bool1_assn
   \<times>\<^sub>a wwide_table_assn TY \<times>\<^sub>a wwide_output_assn TY"

definition wwide_replay :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wwide_table \<Rightarrow> (wreplay_result,ecost) nrest" where
  "wwide_replay TY N mass btab L T g n D den peel fuel base num Ps np a cs = doN {
     ((b,v),cs,rs) \<leftarrow> wwide_pass TY N mass btab L T g n D den peel fuel base num (a,T) cs;
     R \<leftarrow> wbfilt TY Ps np b;
     a \<leftarrow> wmark TY Ps np True b;
     RETURN (R,v,a,cs,rs) }"

sepref_register "wwide_replay TYPE('l::len2)"

sepref_def wwide_replay_impl is "uncurry16 (PR_CONST (wwide_replay TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (wwide_table_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wreplay_assn TYPE('l)"
  unfolding PR_CONST_def wwide_replay_def
  by sepref_solver

definition Kwide_replay :: "(char list,nat) acost" where
  "Kwide_replay = Kwide_pass + Kshape0"

lemma wfR2_Kwide_replay: "wfR2 Kwide_replay"
  unfolding Kwide_replay_def using wfR2_Kwide_pass wfR2_Kshape0 by simp

context candidate_attempt
begin

abbreviation "machine_replay TY \<equiv> wwide_replay TY N mass btab L (G.vol P) B.bG wide_count D
   wide_den wide_peel (2^(2^e))"

definition replay_answer where
  "replay_answer cs xs base a y \<longleftrightarrow>
     (\<exists>rs. y = (sorted_list_of_set (attempt_region cs), G.vol (attempt_region cs), a,
                 replicate base None @ map Some xs, map Some rs) \<and>
       map fst rs = map fst xs \<and>
       map wdirected_abs rs = snd (tval (saved_pass (map wsaved_abs xs) (a,G.vol P))) \<and>
       map (\<lambda>r. rabs (fst (wdirected_abs r)) (snd (wdirected_abs r))) rs =
          wide_trace select_saved wide_peel cs P)"

theorem wwide_replay_bound:
  assumes good: "list_all2 saved_ok cs (map wsaved_abs xs)"
    and ps: "sorted_wrt (<) Ps" "set Ps = P"
    and init: "length a = N" "marked a = P"
    and ml: "length mass = N" and C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and bt: "Tm < length btab"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and size: "base + length xs < max_snat LENGTH('l)"
  shows "machine_replay TYPE('l) base (length xs) Ps (length Ps) a (replicate base None @ map Some xs)
    \<le> SPECT (emb (replay_answer cs xs base a) (lift_acost (replay_units cs *m Kwide_replay)))"
proof -
  have k: "Kwide_pass \<le> Kwide_replay" "Kshape0 \<le> Kwide_replay"
    unfolding Kwide_replay_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  note K = Kshape0_parts[THEN acost_le_trans_nat, OF k(2)]
  have mk: "blk_mk + for_it_cost \<le> 3 *m Kwide_replay" by (rule le_nK[OF K(18)]) simp
  have ex: "for_exit_cost \<le> 1 *m Kwide_replay" using K(2) by (simp add: costmult_one)
  note W = spec_weaken[OF wwide_pass_bound[OF good init ml C large bt fit size] costmult_mono_right[OF k(1)]]
  have l: "length Ps = card P" using ps distinct_card[of Ps] by (simp add: strict_sorted_iff)
  have ids: "set Ps \<subseteq> {..<N}" using P(1) region ps by blast
  have n: "length Ps \<le> N" using card_mono[OF _ ids] l ps by simp
  have nb: "N \<le> B" using C by (simp add: bconst_def)
  have np: "length Ps < max_snat LENGTH('l)" "length Ps + length Ps + 1 < max_snat LENGTH('l)"
    using cube_fit(3)[OF fit] n nb by linarith+
  have price: "replay_units cs = pass_units cs + ((length Ps + 2) + ((3*length Ps + 1) + 0))"
    unfolding l by arith
  show ?thesis unfolding wwide_replay_def price
    apply (rule spec_bindK[OF W])
    subgoal for y
    proof -
      assume ans: "pass_answer cs xs base (a,G.vol P) y"
      have active: "wide_state_ok (attempt_region cs) (fst y)"
        using ans unfolding pass_answer_def by blast
      obtain rs where rows: "fst (snd y) = replicate base None @ map Some xs"
        "snd (snd y) = map Some rs" "map fst rs = map fst xs"
        "(fst y,map wdirected_abs rs) = tval (saved_pass (map wsaved_abs xs) (a,G.vol P))"
        "map (\<lambda>r. rabs (fst (wdirected_abs r)) (snd (wdirected_abs r))) rs =
           wide_trace select_saved wide_peel cs P"
        using ans unfolding pass_answer_def by blast
      note records = arg_cong[OF rows(4), of snd, unfolded snd_conv]
      note X = replay_extract[OF ps init active]
      have v: "\<forall>u\<in>set Ps. u < length (fst (fst y))"
        using ids active unfolding wide_state_ok_def by auto
      note F = wbfilt_spec[OF refl np(1) v np(2) K(15,2,8)]
      note R = wmark_simr[OF refl np(1) v mk ex, of True, unfolded simr_def tick_simps]
      show ?thesis
        apply (simp only: case_prod_beta)
        apply (rule spec_bindK[OF F], hypsubst)
        apply (rule spec_bindK[OF R], hypsubst)
        apply (rule spec_retK)
        unfolding replay_answer_def X rows(1,2)
        by (rule exI[where x=rs], intro conjI refl rows(3,5) records)
    qed
    done
qed

lemmas wwide_replay_llvm =
  llvm_costed_refinement[OF wwide_replay_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wwide_replay_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.wwide_replay_llvm wfR2_Kwide_replay})
  then () else error "Unexpected oracle in residual extraction"
\<close>

end
