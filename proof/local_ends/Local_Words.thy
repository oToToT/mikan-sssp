section \<open>Storage and counters of a capped step\<close>
theory Local_Words
  imports Local_Tags
begin

hide_const (open) Correctness.cost

type_synonym wsized_node = "nat \<times> nat \<times> wnode"
abbreviation "wsized_node_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a wnode_assn TY"

type_synonym wrws = "bool list \<times> bool list \<times> nat list \<times> nat list \<times> nat list option list \<times> vworkspace"
abbreviation "wrws_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a
  wgs_nat TY \<times>\<^sub>a wgs_nat TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a vworkspace_assn TY"

definition sized_node where
  "sized_node Ps node (x::wsized_node) \<longleftrightarrow> (case x of (nk,no,nd) \<Rightarrow>
    wnode_full nd \<and> nabs (wnab Ps nd) = node \<and> nsorted (wnab Ps nd) \<and>
    nk = length (node_kids node) \<and> no = length (node_outer node))"

definition Kpiece :: "(char list,nat) acost" where
  "Kpiece = Kshape0 + (Kvheavy + Kvcollect)"
lemma wfR2_Kpiece: "wfR2 Kpiece"
  unfolding Kpiece_def by (intro wfR2_add[OF wfR2_Kshape0] wfR2_add[OF wfR2_Kvheavy wfR2_Kvcollect])
lemma Kpiece_parts: "Kshape0 \<le> Kpiece" "Kvheavy \<le> Kpiece" "Kvcollect \<le> Kpiece"
  unfolding Kpiece_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemmas Kpiece_ops = Kshape0_parts[THEN acost_le_trans_nat, OF Kpiece_parts(1)]
abbreviation "piece_cost P n \<equiv> SPECT (emb P (lift_acost (n *m Kpiece)))"

lemma piece_mark:
  assumes np: "length Ps < max_snat LENGTH('l::len2)"
    and mem: "set Ps \<subseteq> {..<length ua}"
  shows "wmark TYPE('l) Ps (length Ps) x ua \<le>
     piece_cost (\<lambda>v. v = fold (\<lambda>i a. a[i := x]) Ps ua) (3*length Ps+1)"
proof -
  have v: "\<forall>v\<in>set Ps. v < length ua" using mem by auto
  have mk: "blk_mk + for_it_cost \<le> 3 *m Kpiece" by (rule le_nK[OF Kpiece_ops(18)]) simp
  have exit: "for_exit_cost \<le> 1 *m Kpiece" by (simp only: costmult_one Kpiece_ops)
  show ?thesis by (rule wmark_simr[OF refl np v mk exit, of x, unfolded simr_def tick_simps])
qed

context band_ram
begin

definition mask_ok where
  "mask_ok P a \<longleftrightarrow> length a=N \<and> marked a \<subseteq> P"
abbreviation "blank a \<equiv> mask_ok {} a"

lemma ps_canonical:
  assumes Ps: "sorted_wrt (<) Ps" "set Ps=P"
  shows "sorted_list_of_set P = Ps"
proof -
  have d: "remdups Ps = Ps" and so: "sorted Ps" using Ps(1) by (simp_all add: strict_sorted_iff)
  show ?thesis by (simp only: Ps(2)[symmetric] sorted_list_of_set_sort_remdups d sorted_sort_id[OF so])
qed

lemma mask_mark:
  assumes V: "P \<subseteq> {..<N}" and Ps: "set Ps=P" and ok: "mask_ok P a"
  shows "marked (fold (\<lambda>v a. a[v := True]) Ps a) = P"
    "length (fold (\<lambda>v a. a[v := True]) Ps a) = N"
    "blank (fold (\<lambda>v a. a[v := False]) Ps a)"
proof -
  have n: "length a=N" and sub: "marked a \<subseteq> P" using ok unfolding mask_ok_def by auto
  note fold = fold_mark[OF n V[folded Ps]]
  show "marked (fold (\<lambda>v a. a[v := True]) Ps a) = P"
    using fold[of True] sub V Ps unfolding marked_def by auto
  show "length (fold (\<lambda>v a. a[v := True]) Ps a) = N" by (rule conjunct1[OF fold])
  show "blank (fold (\<lambda>v a. a[v := False]) Ps a)" using fold[of False] sub V Ps
    unfolding mask_ok_def marked_def by auto
qed

lemma filtered_mask:
  assumes Ps: "sorted_wrt (<) Ps" "set Ps=P" and V: "P \<subseteq> {..<N}" and ok: "mask_ok P a"
  shows "sorted_wrt (<) (filter ((!) a) Ps)" "set (filter ((!) a) Ps) = marked a"
  using Ps V ok unfolding mask_ok_def marked_def by (auto intro: sorted_wrt_filter)

end

context local_grid_ram
begin

definition scratch_ok where
  "scratch_ok t (x::wrws) \<longleftrightarrow> (case x of (u,w,p,q,bk,Y) \<Rightarrow>
    blank u \<and> blank w \<and> zeroed p \<and> zeroed q \<and>
    (\<exists>bs. bk=map Some bs \<and> emptied N bs) \<and> vq_local m t Y)"

abbreviation "single_al P \<equiv> cap_allowance P (sorted_list_of_set P) P P"

lemma piece_fit:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps=P"
  shows "length Ps \<le> G.vol P" "P \<subseteq> {..<N}" "length Ps < max_snat LENGTH('l)"
    "length Ps + length Ps + 1 < max_snat LENGTH('l)" "6 * length Ps + 5 < max_snat LENGTH('l)"
    "128 < max_snat LENGTH('l)" "512 < max_snat LENGTH('l)"
    "128 * cap_shells < max_snat LENGTH('l)" "512 * Gr.N0 < max_snat LENGTH('l)"
    "D div cap_shells + 1 < max_snat LENGTH('l)" "G.vol P < max_snat LENGTH('l)"
    "single_al P < max_snat LENGTH('l)"
proof -
  let ?M = "max_snat LENGTH('l)"
  have f: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  show len: "length Ps \<le> G.vol P" by (rule thin_capacity[OF f Ps(2) P])
  show "P \<subseteq> {..<N}" using P region by blast
  note C = cube_fit[OF word(1)]
  note S = thin_parameters[OF P bounds(1)]
  have pos: "1 \<le> L" using L_band by simp
  have big: "512 \<le> H" using S(3)[unfolded heavy_grid_length] pos by arith
  have H: "128 * H < ?M" by (rule C(2)) (use big in arith)+
  show "length Ps < ?M" "length Ps + length Ps + 1 < ?M" "6*length Ps+5 < ?M" "128 < ?M" "512 < ?M"
    "D div cap_shells + 1 < ?M" "G.vol P < ?M" "single_al P < ?M"
    using H C(1) S len big div_le_dividend[of D cap_shells] cap_total[OF P] by arith+
  have shell: "cap_shells \<le> H" using grid(1) by (simp add: algebra_simps)
  show fit: "128 * cap_shells < ?M" using H shell by arith
  have "4*Gr.N0 \<le> cap_shells" by (rule mult_le_mono1) simp
  then show "512*Gr.N0 < ?M" using fit by arith
qed

lemma piece_sum:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps=P"
  shows "wsum TYPE('l) mass Ps (length Ps) \<le> piece_cost (\<lambda>x. x = G.vol P) (2*length Ps+1)"
proof -
  note f = piece_fit[OF P Ps]
  have sum: "sum_list (map ((!) mass) Ps) = G.vol P" unfolding G.vol_def
    by (subst sum_list_distinct_conv_sum_set) (use Ps in \<open>simp_all add: strict_sorted_iff\<close>)
  have v: "\<forall>v\<in>set Ps. v < length mass" using f(2) Ps(2) mass_len by auto
  have sm: "blk_sb + for_it_cost \<le> 2 *m Kpiece" by (rule le_nK[OF Kpiece_ops(17)]) simp
  have exit: "for_exit_cost \<le> 1 *m Kpiece" by (simp only: costmult_one Kpiece_ops)
  show ?thesis by (rule wsum_simr[OF refl f(3) v f(11)[folded sum] sm exit, unfolded simr_def tick_simps sum])
qed

end

end
