section \<open>Following the actual sequence of remainders\<close>
theory Batch_Chain_W
  imports Batch_Iteration_W
begin

inductive complete_chain :: "('a \<Rightarrow> 'a option) \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> bool" for f where
  final: "f a = None \<Longrightarrow> complete_chain f a [a]"
| more: "f a = Some b \<Longrightarrow> complete_chain f b bs \<Longrightarrow> complete_chain f a (a#bs)"

lemma chain_ne: "complete_chain f a xs \<Longrightarrow> xs \<noteq> []"
  by (erule complete_chain.cases) simp_all

lemma chain_trace:
  fixes step :: "'a \<Rightarrow> 'a option"
  assumes "step (last (batch_trace step k A)) = None"
  shows "complete_chain step A (batch_trace step k A)"
  using assms
proof (induction k arbitrary: A)
  case 0 then show ?case by (simp add: complete_chain.final)
next
  case (Suc k)
  show ?case
  proof (cases "step A")
    case None then show ?thesis by (simp add: complete_chain.final)
  next
    case (Some R)
    have ne: "batch_trace step k R \<noteq> []" by (cases k) simp_all
    have last: "step (last (batch_trace step k R)) = None" using Suc.prems by (simp add: Some ne)
    show ?thesis using complete_chain.more[OF Some Suc.IH[OF last]] by (simp add: Some)
  qed
qed

context band_ram
begin

abbreviation "pass_steps X \<equiv> next_division X (2^e_pass) (batch_search X e_pass)"
abbreviation "slots_for X As \<equiv> sum_list (map (\<lambda>A. length (exact_targets X A)) As)"
abbreviation "epochs_for As \<equiv> sum_list (map (\<lambda>A. 18*G.vol A) As)"
abbreviation "cuts_for X As \<equiv> concat (map (pass_cuts X e_pass) As)"
abbreviation "driver_allowance price As \<equiv>
   sum_list (map (\<lambda>A. 1+(price A + transition_limit A)) As) + 1"

definition driver_done where
  "driver_done n X cs U tree t mem z \<longleftrightarrow> (case z of (((vs,retry,x,pa,qa),env),work) \<Rightarrow>
     vs = remaining_array U \<and> \<not>retry \<and> sized_layout (snd vs) tree x \<and> zeroed pa \<and> zeroed qa \<and>
     driver_env n X cs U t env \<and> mem work)"

lemma post_done:
  assumes post: "driver_post n X cs A t mem z" and stop: "continuation X A = None"
  shows "driver_done n X (extend_cuts X cs A) (after_pass X A) (pass_node X A) (t+18*G.vol A) mem z"
  using post stop unfolding driver_post_def resolved_ok_def driver_done_def case_prod_unfold
  by (auto split: if_splits)

abbreviation "chain_result n X cs As t mem \<equiv> driver_done n X (cs@cuts_for X As)
    (after_pass X (last As)) (pass_node X (last As)) (t+epochs_for As) mem"

text \<open>Reserve two independent epoch ranges. One is for searches inside
  a division. The other is for the searches around sets of compact leaves.
  Each division can use its time allowance as an upper bound on the number
  of epochs it consumes.\<close>

theorem driver_chain:
  fixes mem :: "nat \<Rightarrow> seek_ws \<Rightarrow> bool"
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and on: "(2::nat)^(2*2^e_pass) \<le> G.vol X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab"
    and C: "bconst B" and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)"
      "2^r < max_snat LENGTH('l)" "n < max_snat LENGTH('l)"
    and chain: "complete_chain (pass_steps X) A As"
    and sub: "\<And>R. R \<in> set As \<Longrightarrow> R \<subseteq> X"
    and div: "\<And>R u. R \<in> set As \<Longrightarrow> u + price R \<le> B \<Longrightarrow>
       division_step X R dc build_div (mem u) (mem (u+price R)) (price R) K"
    and pre: "driver_pre n X cs A t (mem p) z"
    and budgets: "length cs + slots_for X As \<le> n" "t + epochs_for As \<le> B" "p + sum_list (map price As) \<le> B"
  shows "wdriver TYPE('l) build_div dc (batch_cfg X) z \<le>
    SPECT (emb (chain_result n X cs As t (mem (p + sum_list (map price As))))
      (lift_acost (driver_allowance price As *m Kdriver K)))"
  using chain sub div pre budgets
proof (induction arbitrary: cs t p z rule: complete_chain.induct)
  case (final A)
  note pre = final.prems(3)
  have A: "A \<subseteq> X" by (rule final.prems(1)) simp
  have space: "length cs + length (exact_targets X A) \<le> n" and clk: "t + 18*G.vol A \<le> B"
    and p: "p + price A \<le> B" using final.prems(4-6) by simp_all
  have div: "division_step X A dc build_div (mem p) (mem (p+price A)) (price A) K"
    by (rule final.prems(2)[OF _ p]) simp
  note step = driver_step[OF X inv A on b data pre div space C clk fit]
  show ?case unfolding wdriver_def
    apply (simp only: list.map sum_list.Cons sum_list.Nil add_0_right add.assoc[of 1 "price A + transition_limit A" 1])
    apply (rule driver_again[where body="wdriver_body TYPE('l) build_div dc (batch_cfg X)", OF pre_guard[OF pre] step _ driver_parts(3)])
    subgoal premises h for y
      apply (rule driver_exit[OF end_guard[OF h final.hyps] _ driver_parts(3)])
      using post_done[OF h final.hyps] by simp
    done
next
  case (more A R As)
  note pre = more.prems(3)
  have A: "A \<subseteq> X" by (rule more.prems(1)) simp
  have space: "length cs + length (exact_targets X A) \<le> n" and clk: "t + 18*G.vol A \<le> B"
    and p: "p + price A \<le> B" using more.prems(4-6) unfolding list.map sum_list.Cons by arith+
  have div: "division_step X A dc build_div (mem p) (mem (p+price A)) (price A) K"
    by (rule more.prems(2)[OF _ p]) simp
  note step = driver_step[OF X inv A on b data pre div space C clk fit]
  have cost: "driver_allowance price (A#As) = 1+(price A + transition_limit A + driver_allowance price As)"
    by (simp add: add.assoc)
  show ?case unfolding wdriver_def cost
    apply (rule driver_again[where body="wdriver_body TYPE('l) build_div dc (batch_cfg X)", OF pre_guard[OF pre] step _ driver_parts(3)])
    subgoal premises h for y
    proof -
      note resume = post_again(2)[OF h more.hyps(1)]
      have hits: "length (pass_cuts X e_pass A) \<le> length (exact_targets X A)"
        using h unfolding driver_post_def by blast
      have room: "length (extend_cuts X cs A) + slots_for X As \<le> n"
        using hits more.prems(4) unfolding length_append list.map sum_list.Cons by arith
      have clk': "t + 18*G.vol A + epochs_for As \<le> B"
        and p': "p + price A + sum_list (map price As) \<le> B"
        using more.prems(5,6) by (simp_all add: add.assoc)
      have sub: "Q \<subseteq> X" if "Q \<in> set As" for Q by (rule more.prems(1)) (simp add: that)
      have build: "division_step X Q dc build_div (mem u) (mem (u+price Q)) (price Q) K"
        if "Q \<in> set As" "u + price Q \<le> B" for Q u by (rule more.prems(2)[OF _ that(2)]) (simp add: that)
      note ih = more.IH[OF sub build resume room clk' p']
      show ?thesis using ih by (simp add: wdriver_def chain_ne[OF more.hyps(2)] add.assoc)
    qed
    done
qed

end

end
