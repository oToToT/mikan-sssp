section \<open>Using the band shell scans for a heavy ending\<close>
theory Deep_Rebase
  imports Deep_Grid "Mikan_Deep.Deep_Heavy"
begin

text \<open>The ordinary heavy split scans the interval from \<open>D\<close> to \<open>2*D\<close>.
  The heavy ending scans from \<open>7*D\<close> to \<open>8*D\<close> at the same resolution.
  Translate each recorded distance by \<open>6*D\<close>, flooring at zero. No scan
  distinguishes distances below that offset, including the two scans
  at the boundaries of a padded shell.\<close>

definition rebased :: "nat \<Rightarrow> helem list \<Rightarrow> helem list" where
  "rebased a ps = map (\<lambda>(k,v). (int (nat (k - int a)),v)) ps"

lemma rebased_snd [simp]: "map snd (rebased a ps) = map snd ps"
  by (induction ps) (auto simp: rebased_def split: prod.splits)

lemma rebased_len [simp]: "length (rebased a ps) = length ps"
  by (simp add: rebased_def)

lemma rebased_vol [simp]: "vol_pts ms (rebased a ps) = vol_pts ms ps"
  by (induction ps) (auto simp: rebased_def vol_pts_def split: prod.splits)

lemma upto_rebased:
  "upto (int r) (rebased a ps) = rebased a (upto (int (a+r)) ps)"
proof -
  have test: "int (nat (k - int a)) \<le> int r \<longleftrightarrow> k \<le> int (a+r)" for k
    by (cases "k < int a"; simp add: int_nat_eq; linarith)
  show ?thesis
    unfolding upto_def rebased_def
    by (induction ps) (auto simp: test split: prod.splits)
qed

lemma rebased_prefix:
  "prefix_ball (rebased a ps) r = prefix_ball ps (a+r)"
  "prefix_weight ms (rebased a ps) r = prefix_weight ms ps (a+r)"
  by (simp_all only: prefix_ball_def prefix_weight_def upto_rebased rebased_snd rebased_vol)

lemma rebased_band:
  assumes w: "w \<le> r"
  shows "prefix_band (rebased a ps) r w = prefix_band ps (a+r) w"
  using w by (simp add: prefix_band_def rebased_prefix add.assoc add_diff_assoc)

definition trebase :: "nat \<Rightarrow> helem list \<Rightarrow> helem list tick" where
  "trebase a ps = tmap 6 (\<lambda>(k,v). (int (nat (k - int a)),v)) ps"

lemma trebase_eq: "trebase a ps = step (7 * length ps + 1) (rebased a ps)"
  by (simp add: trebase_def tmap_eq rebased_def)

lemma trebase_mag:
  assumes "mag ps \<le> B"
  shows "tmag (trebase a ps) \<le> B" "mag (rebased a ps) \<le> B"
proof -
  have small: "nat \<bar>int (nat (k - int a))\<bar> \<le> nat \<bar>k\<bar>" for k
    by linarith
  have elem: "mag (int (nat (k - int a)), v) \<le> B" if "(k,v) \<in> set ps" for k v
  proof -
    have m: "mag (k,v) \<le> B" by (rule order.trans[OF mag_list_elem[OF that] assms])
    show ?thesis using small[of k] m by (simp only: mag_simps max.bounded_iff; blast intro: order.trans)
  qed
  show b: "mag (rebased a ps) \<le> B"
    unfolding mag_list_le rebased_def set_map
  proof (intro ballI)
    fix x assume "x \<in> (\<lambda>(k,v). (int (nat (k - int a)),v)) ` set ps"
    then obtain k v where p: "(k,v) \<in> set ps" "x = (int (nat (k - int a)),v)" by auto
    show "mag x \<le> B" unfolding p(2) by (rule elem[OF p(1)])
  qed
  show "tmag (trebase a ps) \<le> B" by (simp only: trebase_eq tmag_simps b)
qed

context band_divider
begin

lemma ending_offset: "ending_radius i = 6*D + hvrad i"
proof -
  have H: "hS \<noteq> 0" using params_pos(5) by simp
  have "hvrad i = D + D*i div hS" unfolding hvrad_def by (simp only: distrib_left div_mult_self3[OF H])
  then show ?thesis unfolding ending_radius_def wide_radius_def by (simp add: add_ac)
qed

lemma rebased_ending:
  "band_heavy_node_at P hvrad (rebased (6*D) ps) (rebased (6*D) qs) = ending_node P ps qs"
proof -
  have w: "hw \<le> hvrad i" for i
    unfolding hw_def by (rule order.trans[OF div_le_dividend hvrad_low])
  show ?thesis unfolding ending_node_def band_heavy_node_at_def
    by (simp only: Let_def rebased_prefix rebased_band[OF w] ending_offset)
qed

end

context band_ram
begin

definition rdeep_ending ::
  "nat list \<Rightarrow> nat \<Rightarrow> helem list \<Rightarrow> helem list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
     (rnode \<times> nat list \<times> nat list) tick" where
  "rdeep_ending Ps T ps qs pa qa = do {
    a \<leftarrow> step 1 (6*D);
    left \<leftarrow> trebase a ps;
    right \<leftarrow> trebase a qs;
    rhsets Ps T left right pa qa }"

lemma rdeep_ending_spec:
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and Ps: "sorted_wrt (<) Ps" "set Ps = P" and T: "T = G.vol P"
    and ag: "\<And>u. u \<le> 8*D \<Longrightarrow> prefix_ball ps u = prefix_ball (ending_points True P s) u \<and>
        prefix_weight mass ps u = prefix_weight mass (ending_points True P s) u"
      "\<And>u. u \<le> 8*D \<Longrightarrow> prefix_ball qs u = prefix_ball (ending_points False P s) u \<and>
        prefix_weight mass qs u = prefix_weight mass (ending_points False P s) u"
    and d1: "distinct (map snd ps)" "\<forall>x \<in> set (map snd ps). x < N"
    and d2: "distinct (map snd qs)" "\<forall>x \<in> set (map snd qs). x < N"
    and pa: "length pa = N" "\<forall>v<N. pa ! v = 0" and qa: "length qa = N" "\<forall>v<N. qa ! v = 0"
  defines "x \<equiv> rdeep_ending Ps T ps qs pa qa"
  shows "nabs (fst (tval x)) = computed_ending b P s" "nsorted (fst (tval x))"
    "length (fst (snd (tval x))) = N" "\<forall>v<N. fst (snd (tval x)) ! v = 0"
    "length (snd (snd (tval x))) = N" "\<forall>v<N. snd (snd (tval x)) ! v = 0"
    "ttime x \<le> 68 * length Ps + 131 * length ps + 131 * length qs + 283"
proof -
  let ?p = "rebased (6*D) ps" and ?q = "rebased (6*D) qs"
  let ?pRef = "rebased (6*D) (ending_points True P s)"
  let ?qRef = "rebased (6*D) (ending_points False P s)"
  let ?y = "rhsets Ps T ?p ?q pa qa"
  have r: "6*D + u \<le> 8*D" if "u \<le> 2*D" for u using that by linarith
  have agree: "prefix_ball ?p u = prefix_ball ?pRef u \<and> prefix_weight mass ?p u = prefix_weight mass ?pRef u"
      "prefix_ball ?q u = prefix_ball ?qRef u \<and> prefix_weight mass ?q u = prefix_weight mass ?qRef u"
    if "u \<le> 2*D" for u unfolding rebased_prefix using ag[OF r[OF that]] by simp_all
  have dis: "distinct (map snd ?p)" "\<forall>x \<in> set (map snd ?p). x < N"
      "distinct (map snd ?q)" "\<forall>x \<in> set (map snd ?q). x < N"
    using d1 d2 by simp_all
  interpret Wide: csr_regions V mass L N st to eid cst E c "4*D" d arrange
    by (rule csr_regions_axioms)
  have sub: "prefix_ball (rebased (6*D) (ending_points out P s)) u \<subseteq> P"
    if "u \<le> 2*D" for u out
  proof -
    interpret S: settled_balls E c P s out "4*D" mass "ending_points out P s"
      by (rule Wide.region_points(1)[OF P s])
    have cap: "6*D + u \<le> 2*(4*D)" using r[OF that] by simp
    show ?thesis apply (subst rebased_prefix(1)) unfolding prefix_ball_def S.prefix[OF cap] by (auto simp: oriented_ball_def)
  qed
  note H = rhsets_records[OF P Ps T agree dis pa qa sub sub]
  have val: "tval x = tval ?y" unfolding x_def rdeep_ending_def trebase_eq tick_simps ..
  show "nabs (fst (tval x)) = computed_ending b P s"
    by (simp only: val H(1) B.rebased_ending computed_ending_def)
  show "nsorted (fst (tval x))"
    "length (fst (snd (tval x))) = N" "\<forall>v<N. fst (snd (tval x)) ! v = 0"
    "length (snd (snd (tval x))) = N" "\<forall>v<N. snd (snd (tval x)) ! v = 0"
    unfolding val using H(2-6) by simp_all
  show "ttime x \<le> 68 * length Ps + 131 * length ps + 131 * length qs + 283"
    unfolding x_def rdeep_ending_def trebase_eq tick_simps using H(7)[unfolded rebased_len] by linarith
qed

lemma rdeep_ending_mag:
  assumes C: "bconst B" and p: "length ps \<le> B" "vol_pts mass ps \<le> B" "mag ps \<le> B"
    and q: "length qs \<le> B" "vol_pts mass qs \<le> B" "mag qs \<le> B"
    and v: "\<forall>v\<in>set Ps. v < N" and arrays: "mag pa \<le> B" "mag qa \<le> B" "T \<le> B"
  shows "tmag (rdeep_ending Ps T ps qs pa qa) \<le> B"
    "mag (tval (rdeep_ending Ps T ps qs pa qa)) \<le> B"
proof -
  have offset: "mag (6*D) \<le> B" using D_upper bconst_facts(4)[OF C] unfolding mag_nat_def by linarith
  let ?p = "rebased (6*D) ps" and ?q = "rebased (6*D) qs"
  have b: "length ?p \<le> B" "vol_pts mass ?p \<le> B" "length ?q \<le> B" "vol_pts mass ?q \<le> B"
    using p q by simp_all
  note H = rhsets_mag[OF C b v arrays]
  show "mag (tval (rdeep_ending Ps T ps qs pa qa)) \<le> B"
    unfolding rdeep_ending_def trebase_eq tick_simps by (rule H(2))
  show "tmag (rdeep_ending Ps T ps qs pa qa) \<le> B"
    unfolding rdeep_ending_def
    apply (intro tbind_magI step_magI)
    apply (unfold trebase_eq tick_simps tmag_simps)
    by (intro offset trebase_mag(2)[OF p(3)] trebase_mag(2)[OF q(3)] H(1))+
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name band_ram.rdeep_ending};
  val _ = if null (Thm_Deps.all_oracles @{thms trebase_mag band_ram.rdeep_ending_mag band_ram.rdeep_ending_spec})
    then () else error "Unexpected oracle in the heavy ending";
\<close>

end
