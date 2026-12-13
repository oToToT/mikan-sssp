section \<open>Work and storage for each expanded node\<close>
theory Split_Bill_W
  imports "Mikan_Batch_Local.Local_Split_W" "Mikan_Batch_Wide.Batch_Dispatch"
begin

context band_ram
begin

text \<open>The split returns a new search state and restores all the masks
  and position arrays. The epoch is bounded above by the price paid so
  far, even when the number of searches depends on the input.\<close>

definition split_memory :: "nat \<Rightarrow> nat \<Rightarrow> wrws \<Rightarrow> bool" where
  "split_memory B p z \<longleftrightarrow> (case z of (ua,wa,pa,qa,mbk,wm) \<Rightarrow>
    \<exists>bk ws. mbk = map Some bk \<and> rws_ok (ua,wa,pa,qa,bk,ws) \<and>
      wsr RK.K wm ws \<and> wmag B ws \<and> ep ws \<le> p)"

lemma split_memory_mono:
  "split_memory B p z \<Longrightarrow> p \<le> p' \<Longrightarrow> split_memory B p' z"
  by (cases z) (fastforce simp: split_memory_def)

definition split_rows where
  "split_rows P Ps x \<longleftrightarrow> (\<exists>tree. sized_layout Ps tree x \<and>
      node_kids tree = node_kids (budget_shape P) \<and> map snd (node_outer tree) = local_outer_sets P)"

lemma split_decode:
  assumes res: "local_result P Ps z (nd,ua,wa,pa,qa,bk,ws)"
    and ok: "rws_ok (ua,wa,pa,qa,bk,ws)" "wmag B ws" "ep ws \<le> p"
  shows "split_rows P Ps (fst z) \<and> split_memory B p (snd z)"
proof -
  obtain nk no md u v a b' mbk wm where z: "z = ((nk,no,md),u,v,a,b',mbk,wm)" by (cases z) auto
  obtain rn where rn: "local_rows P rn"
    "shrel_full_sized RK.K Ps ((nk,no,md),u,v,a,b',mbk,wm) (rn,ua,wa,pa,qa,bk,ws)"
    using res unfolding local_result_def z snd_conv by blast
  note r = rn(2)[unfolded shrel_full_sized_def shrel_full_def shrel_def prod.case fst_conv]
  have s: "sized_layout Ps (nabs rn) (nk,no,md)"
    using r rn(1) by (simp add: sized_layout_def local_rows_def)
  have x: "split_rows P Ps (nk,no,md)" using rn(1) s unfolding split_rows_def local_rows_def by blast
  have y: "split_memory B p (u,v,a,b',mbk,wm)"
    unfolding split_memory_def prod.case
    by (intro exI[of _ bk] exI[of _ ws]) (use r ok in auto)
  show ?thesis by (simp only: z fst_conv snd_conv x y simp_thms)
qed

abbreviation "split_rate \<equiv> SH * (26 * Suc B.bG + 10)"

lemma local_split_time:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and Ps: "sorted_wrt (<) Ps" "set Ps = P" and ok: "rws_ok W"
  shows "ttime (rshape Ps W) \<le> split_rate * G.vol P"
proof -
  have sorted: "Ps = sorted_list_of_set P" using sorted_set_list[OF Ps(1)] Ps(2) by simp
  have v: "1 \<le> G.vol P" by (rule G.vol_pos[OF P])
  have price: "band_allowance P Ps P P + G.vol P + 1 \<le> (26 * Suc B.bG + 10) * G.vol P"
    unfolding sorted using constructor_allowance[OF P(1)] v by (simp only: distrib_right; linarith)
  show ?thesis by (rule order_trans[OF rshape_spec(4)[OF P(1) Ps ok]])
    (simp only: mult.assoc, rule mult_le_mono2[OF price])
qed

theorem split_bound:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and mem: "split_memory B p z" and C: "bconst B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and data: "Tm < length btab" "length mass = N" and b: "6 \<le> b"
    and bud: "p + split_rate * G.vol P \<le> B"
  shows "wlocal_split TYPE('l) local_cfg D d B.lw Ps (length Ps) z \<le>
    SPECT (emb (\<lambda>y. split_rows P Ps (fst y) \<and> split_memory B (p + split_rate * G.vol P) (snd y))
      (lift_acost ((split_rate * G.vol P) *m Kwbshape)))"
proof -
  obtain ua wa pa qa mbk wm where z: "z = (ua,wa,pa,qa,mbk,wm)" by (cases z) auto
  obtain bk ws where key: "mbk = map Some bk" and ok: "rws_ok (ua,wa,pa,qa,bk,ws)"
    and raw: "wsr RK.K wm ws" "wmag B ws" "ep ws \<le> p"
    using mem unfolding z split_memory_def prod.case by blast
  let ?W = "(ua,wa,pa,qa,bk,ws)"
  let ?x = "rshape Ps ?W"
  note price = local_split_time[OF P Ps ok]
  have ready: "ep ws + ttime ?x \<le> B" by (rule order_trans[OF add_mono[OF raw(3) price] bud])
  have width: "B.lw \<le> B.hw" unfolding B.lw_def B.hw_def
    by (rule div_le_mono2) (use B.residual_grid_order[OF b] B.params_pos(4) in simp_all)
  note m = rshape_mag[OF P(1) Ps ok, unfolded snd_conv, OF raw(2) C ready]
  note w = rshape_spec(3)[OF P(1) Ps ok]
  have clock: "ep (xws (snd (tval ?x))) \<le> p + split_rate * G.vol P"
    by (rule order_trans[OF m(4) add_mono[OF raw(3) price]])
  have K: "Kshape_sized \<le> Kwbshape" unfolding Kwbshape_def by (rule acost_le_add_left)
  note run = simr_mono[OF wlocal_split_simr[OF P(1) Ps ok raw(1,2) C fit data ready width] K, unfolded simr_def]
  obtain rn uu vv pp qq kk ss where eq: "tval ?x = (rn,uu,vv,pp,qq,kk,ss)" by (cases "tval ?x") auto
  note post = split_decode[OF _ w[unfolded eq snd_conv] m(3)[unfolded eq snd_conv] clock[unfolded eq snd_conv]]
  show ?thesis unfolding z key
    apply (rule spec_moreK[OF _ price])
    apply (rule spec_postK[OF run])
    unfolding eq by (erule post)
qed

lemmas split_bound_llvm = llvm_costed_refinement[OF
  wlocal_split_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] split_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.split_bound_llvm})
  then () else error "Oracle in split time bound"
\<close>

end
