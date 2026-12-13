section \<open>The invariant of the traversal loop\<close>
theory Splice_Step
  imports Splice_Loop_W
begin

type_synonym child_table = "(nat set \<times> nat) list"
type_synonym outer_table = "nat set list"
type_synonym walk_mem = "nat \<Rightarrow> seek_ws \<Rightarrow> bool"

definition walk_result :: "nat \<Rightarrow> child_table \<Rightarrow> outer_table \<Rightarrow> walk_mem \<Rightarrow> nat \<Rightarrow> wwalk_state \<Rightarrow> bool" where
  "walk_result n ks os R p x \<longleftrightarrow> fst x = output_rows n ks os \<and> R p (snd x)"

text \<open>A call appends its rows after the caller's existing prefix. The
  work limit of a subtree depends on its padded domain and parameter.
  Passing a smaller exact subset does not change the search cost.\<close>

definition walk_call where
  "walk_call (H::wwalk) depth n B R P e A keys sets price \<longleftrightarrow>
    (\<forall>ks os p env. length ks + length keys \<le> n \<longrightarrow> length os + length sets \<le> n \<longrightarrow>
       p + price \<le> B \<longrightarrow> R p env \<longrightarrow>
       H (sorted_list_of_set P,e,sorted_list_of_set A,depth,output_rows n ks os,env) \<le>
       SPECT (emb (walk_result n (ks@keys) (os@sets) R (p+price)) (lift_acost (price *m Kwalk))))"

abbreviation "prefix_kids ks f ts i \<equiv> ks @ issued f (take i ts)"
abbreviation "prefix_sets os g ts i \<equiv> os @ listed g (take i ts)"
abbreviation "prefix_time p h ts i \<equiv> p + elapsed h (take i ts)"
abbreviation "rest_rows ts i \<equiv>
    (unread (kid_index ts i) (read_kids ts), unread i (read_sets ts))"

definition splice_inv where
  "splice_inv ts f g h n ks os R p i (x::wsplice_state) \<longleftrightarrow>
     fst x = kid_index ts i \<and> fst (snd x) = rest_rows ts i \<and>
     walk_result n (prefix_kids ks f ts i) (prefix_sets os g ts i) R (prefix_time p h ts i) (snd (snd x))"

lemma splice_next:
  assumes i: "i < length ts"
  shows "kid_index ts (Suc i) = kid_index ts i + length (action_kids (ts!i))"
    "prefix_kids ks f ts (Suc i) = prefix_kids ks f ts i @ block_kids f (ts!i)"
    "prefix_sets os g ts (Suc i) = prefix_sets os g ts i @ block_sets g (ts!i)"
    "prefix_time p h ts (Suc i) = prefix_time p h ts i + block_time h (ts!i)"
  unfolding take_Suc_conv_app_nth[OF i] by (simp_all add: add.assoc)

lemma splice_limits:
  assumes i: "i < length ts"
    and size: "length ks + length (issued f ts) \<le> n" "length os + length (listed g ts) \<le> n"
    and clock: "p + elapsed h ts \<le> B"
  shows "length (prefix_kids ks f ts i) + length (block_kids f (ts!i)) \<le> n"
    "length (prefix_sets os g ts i) + length (block_sets g (ts!i)) \<le> n"
    "prefix_time p h ts i + block_time h (ts!i) \<le> B"
proof -
  have a: "length ks + length (issued f (us @ vs)) \<le> n \<Longrightarrow> length (ks @ issued f us) \<le> n" for us vs
    by (simp only: length_append map_append concat_append; arith)
  have b: "length os + length (listed g (us @ vs)) \<le> n \<Longrightarrow> length (os @ listed g us) \<le> n" for us vs
    by (simp only: length_append map_append concat_append; arith)
  have c: "p + elapsed h (us @ vs) \<le> B \<Longrightarrow> p + elapsed h us \<le> B" for us vs
    by (simp only: map_append sum_list_append; arith)
  have ks: "length (prefix_kids ks f ts (Suc i)) \<le> n"
    by (rule a[where vs="drop (Suc i) ts"]) (simp only: append_take_drop_id size)
  have os: "length (prefix_sets os g ts (Suc i)) \<le> n"
    by (rule b[where vs="drop (Suc i) ts"]) (simp only: append_take_drop_id size)
  have t: "prefix_time p h ts (Suc i) \<le> B"
    by (rule c[where vs="drop (Suc i) ts"]) (simp only: append_take_drop_id clock)
  show "length (prefix_kids ks f ts i) + length (block_kids f (ts!i)) \<le> n"
    "length (prefix_sets os g ts i) + length (block_sets g (ts!i)) \<le> n"
    "prefix_time p h ts i + block_time h (ts!i) \<le> B"
    using ks os t by (simp_all only: splice_next[OF i] length_append)
qed

lemma splice_step:
  assumes i: "i < length ts" and order: "aligned_rows 0 0 ts"
    and fit: "length ts < max_snat LENGTH('l::len2)" "n < max_snat LENGTH('l)"
    and size: "length ks + length (issued f ts) \<le> n" "length os + length (listed g ts) \<le> n"
    and clock: "p + elapsed h ts \<le> B"
    and call: "\<And>P e A. Descend P e A \<in> set ts \<Longrightarrow> walk_call H depth n B R P e A (f (P,e)) (g (P,e) A) (h (P,e))"
    and inv: "splice_inv ts f g h n ks os R p i x"
  shows "wsplice_step TYPE('l) H depth i x \<le>
    SPECT (emb (splice_inv ts f g h n ks os R p (Suc i)) (lift_acost ((block_time h (ts!i) + 6) *m Kwalk)))"
proof -
  let ?j = "kid_index ts i"
  let ?k = "prefix_kids ks f ts i" and ?o = "prefix_sets os g ts i" and ?t = "prefix_time p h ts i"
  let ?buf = "output_rows n ?k ?o"
  let ?env = "snd (snd (snd x))"
  have x: "x = (?j,rest_rows ts i,?buf,?env)" and env: "R ?t ?env"
    using inv[unfolded splice_inv_def walk_result_def] by (auto intro!: prod_eqI)
  note align = aligned_index[OF order i]
  note limit = splice_limits[OF i size clock]
  have j: "?j+?j \<le> Suc i" using align by (cases "ts!i") auto
  have safe: "?j+?j < max_snat LENGTH('l)" "Suc ?j < max_snat LENGTH('l)"
    using fit(1) i j by arith+
  show ?thesis
    apply (subst x)
    unfolding wsplice_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF read_outer[OF i]], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_assertK[OF safe(1)])
     apply (rule spec_bindK[OF specc2_K[OF walk_parts(5)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF walk_parts(7)]], hypsubst)
     apply (rule mif_K[OF _ _ walk_parts(11), where n="block_time h (ts!i) + 2"])
    subgoal premises hit
    proof -
      obtain P e A where t: "ts!i = Descend P e A" using align hit by (cases "ts!i") auto
      have act: "Descend P e A \<in> set ts" using nth_mem[OF i] t by simp
      note req = call[OF act, unfolded walk_call_def, rule_format]
      have run: "H (sorted_list_of_set P,e,sorted_list_of_set A,depth,?buf,?env) \<le>
        SPECT (emb (walk_result n (?k @ f (P,e)) (?o @ g (P,e) A) R (?t+h (P,e))) (lift_acost (h (P,e) *m Kwalk)))"
        by (rule req[OF _ _ _ env]) (use limit in \<open>simp_all only: t block_kids.simps block_sets.simps block_time.simps\<close>)
      have step: "?j + 1 < max_snat LENGTH('l)" using safe by simp
      note advance = wsuc_simr[OF step walk_parts(5), unfolded simr_def tick_simps]
      show ?thesis unfolding t action_set.simps block_time.simps
        apply (rule spec_moreK)
         apply (rule spec_bindK[OF read_child[OF i t]], hypsubst)
         apply (simp only: prod.case)
         apply (rule spec_bindK[OF advance], hypsubst)
         apply (rule spec_bindK[OF run])
         apply (rule spec_retK[where n=0])
         apply (simp only: splice_inv_def fst_conv snd_conv splice_next[OF i] t action_kids.simps
             block_kids.simps block_sets.simps block_time.simps list.size add_Suc_right add_0_right simp_thms)
        by simp
    qed
    subgoal premises miss
    proof -
      obtain A where t: "ts!i = Separator A" using align miss by (cases "ts!i") auto
      have room: "length ?o < n" using limit(2) unfolding t block_sets.simps by simp
      note emit = spec_weaken[OF emit_band[OF room fit(2)] costmult_mono_right[OF walk_parts(2)]]
      show ?thesis unfolding t action_set.simps block_time.simps
        apply (rule spec_moreK)
         apply (rule spec_bindK[OF emit], hypsubst)
         apply (rule spec_retK[where n=0])
         apply (simp only: splice_inv_def fst_conv snd_conv splice_next[OF i] t action_kids.simps
             block_kids.simps block_sets.simps block_time.simps list.size add_0_right append_Nil2
             walk_result_def env simp_thms)
        by simp
    qed
    by simp
qed

end
