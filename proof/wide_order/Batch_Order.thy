section \<open>Recovering wide nodes from chronological cuts\<close>
theory Batch_Order
  imports "Mikan_Driver.Driver_Rate"
begin

abbreviation "directed_cuts mid out ts \<equiv> map cutab (map (peel_of mid) (cuts_in out ts))"

lemma cut_split_length:
  "length (directed_cuts mid True ts) + length (directed_cuts mid False ts) = length ts"
  by (induction ts) (auto split: if_splits)

context nested_word_ram
begin

text \<open>The induction extends the path at its end. Keep the rest of
  the path arbitrary, so the new cut can be prepended to that rest.\<close>

lemma stored_order_suffix:
  assumes hist: "stored_history A cs ts U"
    and suffix: "wide_order (cut_width mid) U (path_plan zs U d) d R ls rs"
  shows "wide_order (cut_width mid) A (path_plan (cs@zs) A d) d R
      (directed_cuts mid True ts @ ls) (directed_cuts mid False ts @ rs)"
  using hist suffix
proof (induction arbitrary: zs ls rs rule: stored_history.induct)
  case (start A)
  then show ?case by simp
next
  case (extend A cs ts U z t)
  obtain h r0 out p where z: "z = (h,r0,out,p)" by (cases z) auto
  have dir: "fst t = out" and cut: "rcut (cutab (peel_of mid t)) =
    (U - after_wide_cut U (Some z),batch_pad U z,batch_band U (cut_width mid) z)"
    using extend.hyps(2) unfolding stored_cut_def z fst_conv snd_conv by blast+
  show ?case
  proof (cases out rule: bool.exhaust)
    case True
    note more = wide_order_left[OF extend.prems[unfolded z True after_wide_cut.simps if_True]
        cut[unfolded z True after_wide_cut.simps batch_pad.simps batch_band.simps if_True]]
    have step: "wide_order (cut_width mid) U (path_plan (z#zs) U d) d R (cutab (peel_of mid t)#ls) rs"
      using more by (simp add: z True)
    show ?thesis using extend.IH[OF step] by (simp add: dir True)
  next
    case False
    note more = wide_order_right[OF extend.prems[unfolded z False after_wide_cut.simps if_False]
        cut[unfolded z False after_wide_cut.simps batch_pad.simps batch_band.simps if_False]]
    have step: "wide_order (cut_width mid) U (path_plan (z#zs) U d) d R ls (cutab (peel_of mid t)#rs)"
      using more by (simp add: z False)
    show ?thesis using extend.IH[OF step] by (simp add: dir False)
  qed
qed

lemma stored_order:
  assumes hist: "stored_history A cs ts U"
  shows "wide_order (cut_width mid) A (path_plan cs A d) d U
    (directed_cuts mid True ts) (directed_cuts mid False ts)"
proof -
  have base: "wide_order (cut_width mid) U (path_plan [] U d) d U [] []"
    by (simp add: wide_order_def)
  show ?thesis using stored_order_suffix[OF hist base] by simp
qed

lemma stored_entries:
  assumes hist: "stored_history A cs ts U" and A: "A \<subseteq> V"
  shows "cut_entries (map cutab (map (peel_of mid) ts)) + 48*G.vol U \<le> 48*G.vol A"
  using hist A
proof (induction rule: stored_history.induct)
  case (start A) then show ?case by simp
next
  case (extend A cs ts U z t)
  let ?R = "after_wide_cut U (Some z)"
  note UV = subset_trans[OF history_size(2)[OF extend.hyps(1)] extend.prems]
  have bal: "G.vol U = G.vol (U-?R) + G.vol ?R"
    using G.vol_mono[OF after_wide_sub UV, of "Some z"] G.vol_diff[OF after_wide_sub UV, of "Some z"] by arith
  have size: "rsize (cutab (peel_of mid t)) \<le> 16 * G.vol (U-?R)"
    using extend.hyps(2) unfolding stored_cut_def cutab_def peel_of_def by (cases t; cases mid; auto split: prod.splits)
  note good = stored_good[where mid=mid, OF extend.hyps(2) subset_refl]
  have sz: "sum_list (map length (cut3 (cutab (peel_of mid t)))) \<le> 48*G.vol (U-?R)"
    using cut3_good(3)[OF good] size by arith
  show ?case using extend.IH[OF extend.prems] sz bal
    by (simp only: map_append list.map concat_append concat.simps append_Nil2 sum_list_append; arith)
qed

lemma directed_entries:
  assumes hist: "stored_history A cs ts U" and A: "A \<subseteq> V"
  shows "cut_entries (directed_cuts mid True ts) + cut_entries (directed_cuts mid False ts) \<le> 48*G.vol A"
proof -
  have eq: "cut_entries (directed_cuts mid True xs) + cut_entries (directed_cuts mid False xs) =
        cut_entries (map cutab (map (peel_of mid) xs))" for xs
    by (induction xs) (auto simp: add_ac split: if_splits)
  show ?thesis unfolding eq using stored_entries[where mid=mid, OF hist A] by arith
qed

end

end
