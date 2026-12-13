section \<open>Geometry of the capped search at a center\<close>
theory Capped_Geometry
  imports Capped_Local
begin

context band_csr
begin

abbreviation "cap_skin \<equiv> Suc (D div cap_shells)"

definition cap_index :: "nat \<Rightarrow> helem list \<Rightarrow> nat option" where
  "cap_index T ps = (case local_pick L T Gr.G0 (\<lambda>i. prefix_weight mass ps (cap_rad i)) Gr.N0 of
     Some (Light_Cut k i) \<Rightarrow> Some i | _ \<Rightarrow> None)"

definition cap_trial :: "nat \<Rightarrow> helem list \<Rightarrow> (nat set \<times> nat set \<times> nat set) option" where
  "cap_trial T ps = map_option (\<lambda>i. (prefix_ball ps (cap_rad i), prefix_ball ps (cap_rad (Suc i)),
     prefix_band ps (cap_rad i) cap_peel)) (cap_index T ps)"

lemma cap_direction:
  assumes U: "U\<subseteq>P" "P\<subseteq>V" and s: "s\<in>U"
  shows "case cap_trial (G.vol P) (points out U s) of None \<Rightarrow> G.vol P\<le>8*G.vol (divider.ball P s out)
    | Some (A,B,N) \<Rightarrow> s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>U \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c cap_skin U B (U-A) else padded_split E c cap_skin U (U-A) B) \<and>
      (\<exists>h r. rises E c U h \<and> (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>U. r < h v} \<and> U - A = {v\<in>U. h v \<le> r}) \<and> N = band cap_peel h r U)"
proof -
  have UV: "U\<subseteq>V" using U by blast
  interpret S: settled_balls E c U s out D mass "points out U s" by (rule divider.traces[OF UV s])
  let ?T = "G.vol P"
  let ?s = "\<lambda>i. prefix_weight mass (points out U s) (cap_rad i)"
  have vol_eq: "S.vol A = G.vol A" for A by (simp add: G.vol_def)
  have sv: "?s i = G.vol (S.ball (cap_rad i))" if "i \<le> cap_shells" for i
    using S.prefix_facts(2)[of "cap_rad i"] cap_rad_le[OF that] by (simp add: vol_eq)
  have mono: "?s i \<le> ?s (Suc i)" for i by (rule prefix_weight_mono[OF grid_mono]) simp
  have mono': "?s i \<le> ?s j" if "i \<le> j" for i j using lift_Suc_mono_le[of ?s, OF mono that] .
  have pos: "0 < ?s 0" using sv[of 0] S.center_mass[of "cap_rad 0"] by (simp add: vol_eq)
  have T: "?T \<le> 2^L" using G.vol_mono[OF U(2) subset_refl] G.mass_U by (simp add: G.vol_def)
  obtain z where ch: "local_pick L ?T Gr.G0 ?s Gr.N0 = Some z" and zc: "case z of
      Heavy_Block k \<Rightarrow> k<Gr.N0 \<and> (?T+7) div 8 \<le> ?s (4*Gr.G0*Suc k)
    | Light_Cut k i \<Rightarrow> k<Gr.N0 \<and> ?s (4*Gr.G0*Suc k) < (?T+7) div 8 \<and>
        4*Gr.G0*k+Gr.G0 \<le> i \<and> i < 4*Gr.G0*k+3*Gr.G0 \<and> band_cut_test L ?T Gr.G0 ?s i"
    using Gr.local_pick_total[OF T[unfolded L_band] pos mono] unfolding L_band by blast
  have end_le: "4*Gr.G0*Suc k \<le> cap_shells" if "k < Gr.N0" for k by (rule mult_le_mono2) (use that in simp)
  show ?thesis
  proof (cases z)
    case (Heavy_Block k)
    have k: "k < Gr.N0" "(?T+7) div 8 \<le> ?s (4*Gr.G0*Suc k)" using zc by (simp_all add: Heavy_Block)
    have none: "cap_trial ?T (points out U s) = None" using ch by (simp add: cap_trial_def cap_index_def Heavy_Block)
    have "?s (4*Gr.G0*Suc k) = G.vol (S.ball (cap_rad (4*Gr.G0*Suc k)))" by (rule sv[OF end_le[OF k(1)]])
    also have "\<dots> \<le> G.vol (S.ball D)"
      by (rule G.vol_mono[OF S.ball_mono[OF cap_rad_le[OF end_le[OF k(1)]]]]) (use S.ball_sub UV in blast)
    also have "\<dots> \<le> G.vol (divider.ball P s out)"
      by (rule G.vol_mono[OF oriented_ball_subgraph[OF U(1)]]) (use U in \<open>auto simp: oriented_ball_def\<close>)
    finally have "(?T+7) div 8 \<le> G.vol (divider.ball P s out)" using k(2) by linarith
    then show ?thesis unfolding none by simp
  next
    case (Light_Cut k i)
    have k: "k<Gr.N0" "?s (4*Gr.G0*Suc k) < (?T+7) div 8" "4*Gr.G0*k+Gr.G0 \<le> i" "i < 4*Gr.G0*k+3*Gr.G0"
      "band_cut_test L ?T Gr.G0 ?s i" using zc by (simp_all add: Light_Cut)
    have some: "cap_trial ?T (points out U s) = Some (prefix_ball (points out U s) (cap_rad i),
        prefix_ball (points out U s) (cap_rad (Suc i)), prefix_band (points out U s) (cap_rad i) cap_peel)"
      using ch by (simp add: cap_trial_def cap_index_def Light_Cut)
    have ib: "Suc i \<le> cap_shells" "i + Gr.G0 \<le> cap_shells" "i \<le> 4*Gr.G0*Suc k" using k(1,4) end_le[OF k(1)] by simp_all
    have ri: "cap_rad i \<le> 2*D" "cap_rad (Suc i) \<le> 2*D" using cap_rad_le ib by (simp_all add: le_trans[OF cap_rad_le])
    have rw: "cap_rad i + cap_peel \<le> 2*D" using grid_step[of D cap_shells i Gr.G0] cap_rad_le[OF ib(2)] by linarith
    let ?A = "S.ball (cap_rad i)" and ?B = "S.ball (cap_rad (Suc i))"
    have AB: "prefix_ball (points out U s) (cap_rad i) = ?A" "prefix_ball (points out U s) (cap_rad (Suc i)) = ?B"
      using S.prefix_facts(1) ri by simp_all
    have center: "s\<in>?A" by (rule ball_contains_center[OF S.point(1)])
    have nest: "?A\<subseteq>?B" by (rule S.ball_mono[OF grid_mono]) simp
    have small: "G.vol ?A < (?T+7) div 8"
      using sv[of i] mono'[OF ib(3)] k(2) ib(1) by simp
    have thin: "G.vol ?B-G.vol ?A\<le>fraction (G.vol ?A) (bits(?T div G.vol ?A)-1) (24*L)"
      using k(5) sv[OF ib(1)] sv[of i] ib(1) unfolding band_cut_test_def dy_shell_def deficit_def fraction_eq
      by simp
    have split: "if out then padded_split E c cap_skin U ?B (U-?A) else padded_split E c cap_skin U (U-?A) ?B"
    proof -
      have r: "cap_rad i \<le> cap_rad (Suc i)" "cap_rad i + cap_skin \<le> Suc (cap_rad (Suc i))" using grid_step[of D cap_shells i 1] by simp_all
      have eqs: "U \<inter> S.ball (cap_rad i) = ?A" "U \<inter> S.ball (cap_rad (Suc i)) = ?B" using S.ball_sub by blast+
      show ?thesis using oriented_split[OF subset_refl[of U] r, where E=E and c=c and s=s and outward=out]
        by (simp only: eqs)
    qed
    have cut: "\<exists>h r. rises E c U h \<and> (if out then ?A = {v\<in>U. h v \<le> r} \<and> U - ?A = {v\<in>U. r < h v}
          else ?A = {v\<in>U. r < h v} \<and> U - ?A = {v\<in>U. h v \<le> r}) \<and>
          prefix_band (points out U s) (cap_rad i) cap_peel = band cap_peel h r U"
      by (rule exI[of _ S.height], rule exI[of _ "S.level (cap_rad i)"])
        (use S.height_rises S.core_level[OF ri(1)] S.prefix_band_level[OF rw] in \<open>cases out; simp\<close>)
    show ?thesis unfolding some prod.case option.case AB
      using center nest S.ball_sub small thin split cut by blast
  qed
qed

lemma cap_full_trial:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" and s: "s\<in>U"
  shows "cap_full P out U s = Side_Light A B Z \<Longrightarrow>
      cap_trial (G.vol P) (points out U s) = Some (A,B,Z)"
    "cap_full P out U s = Side_Heavy \<Longrightarrow>
      cap_trial (G.vol P) (points out U s) = None"
proof -
  obtain z where ch: "cap_choice (G.vol P) (points out U s) = Some z"
    by (rule cap_full_choice[OF P U s]) blast
  show "cap_full P out U s = Side_Light A B Z \<Longrightarrow>
      cap_trial (G.vol P) (points out U s) = Some (A,B,Z)"
    using ch by (cases z) (auto simp: cap_read_def cap_trial_def cap_index_def inc_le_def)
  show "cap_full P out U s = Side_Heavy \<Longrightarrow>
      cap_trial (G.vol P) (points out U s) = None"
    using ch by (cases z) (auto simp: cap_read_def cap_trial_def cap_index_def inc_le_def)
qed

end
subsection \<open>Two directions and the sum over centers\<close>

context band_csr
begin

abbreviation "at_cap_grid P U W s out \<equiv> cap_side P out (if out then U else W) s"

lemma cap_budget_instance:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  shows "band_doubling (G.vol P) (at_cap_grid P U W s) (\<lambda>B. 2 * G.vol B)"
proof
  show "0<G.vol P" using G.vol_pos[OF P] s U by force
  have sub: "(if out then U else W)\<subseteq>P" and elt: "s\<in>(if out then U else W)" for out using U s by simp_all
  have vol_side: "G.vol (if out then U else W) \<le> G.vol P" for out by (rule G.vol_mono[OF sub P])
  have at: "at_cap_grid P U W s out (G.vol P) = cap_full P out (if out then U else W) s" for out
    by (rule cap_side_facts(3)[OF P sub elt vol_side])
  show "at_cap_grid P U W s out (G.vol P)\<noteq>Side_More" for out unfolding at by (rule cap_side_facts(1)[OF P sub elt])
  show "at_cap_grid P U W s out bud=z \<Longrightarrow> z\<noteq>Side_More \<Longrightarrow> at_cap_grid P U W s out (G.vol P)=z" for out bud z
    using cap_side_facts(2)[OF P sub[of out] elt[of out], of out bud] at[of out] by simp
  show "at_cap_grid P U W s out bud=Side_More \<Longrightarrow> at_cap_grid P U W s out (G.vol P)=Side_Light A B Z \<Longrightarrow>
      bud<2 * G.vol B" for out bud A B Z
    using cap_side_facts(4)[OF P sub[of out] elt[of out], of out bud A B Z] at[of out] by simp
  fix out A B Z assume cut: "at_cap_grid P U W s out (G.vol P)=Side_Light A B Z"
  have tr: "cap_trial (G.vol P) (points out (if out then U else W) s) = Some (A,B,Z)"
    using cap_full_trial(1)[OF P sub[of out] elt[of out]] cut at[of out] by simp
  have inc: "s\<in>A" "A\<subseteq>B" "B\<subseteq>(if out then U else W)"
    using cap_direction[OF sub[of out] P elt[of out], of out] by (simp_all only: tr option.case prod.case; blast)+
  have "1\<le>G.vol B" by (rule G.vol_pos) (use inc sub[of out] P in blast)+
  then show "1\<le>2 * G.vol B" by simp
qed

definition cap_run :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat band_trial option \<times> nat \<times> nat" where
  "cap_run P U W s = double_until (G.vol P) (\<lambda>bud. band_early (cap_side P True U s bud) (cap_side P False W s bud))
     (Suc (bits (G.vol P))) (G.vol {s})"

definition cap_budget_trial :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat band_trial" where
  "cap_budget_trial P U W s = (case fst (cap_run P U W s) of Some r \<Rightarrow> r | None \<Rightarrow> Band_Heavy)"

abbreviation "cap_spent P U W s \<equiv> snd (snd (cap_run P U W s))"

lemma cap_measured:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  shows "cap_spent P U W s \<le> 6*G.vol P"
    "cap_budget_trial P U W s = Band_Cut out A B Z \<Longrightarrow> cap_spent P U W s \<le> 24*G.vol B"
    "cap_budget_trial P U W s = Band_Cut out A B Z \<Longrightarrow> cap_full P out (if out then U else W) s = Side_Light A B Z"
    "cap_budget_trial P U W s = Band_Heavy \<Longrightarrow> cap_full P True U s = Side_Heavy \<and> cap_full P False W s = Side_Heavy"
proof -
  interpret C: band_doubling "G.vol P" "at_cap_grid P U W s" "\<lambda>B. 2 * G.vol B" by (rule cap_budget_instance[OF P U s])
  let ?v = "G.vol {s}"
  let ?T = "G.vol P"
  have sub: "(if out then U else W)\<subseteq>P" and elt: "s\<in>(if out then U else W)" for out using U s by simp_all
  have vol_side: "G.vol (if out then U else W) \<le> ?T" for out by (rule G.vol_mono[OF sub P])
  have at: "at_cap_grid P U W s out ?T = cap_full P out (if out then U else W) s" for out
    by (rule cap_side_facts(3)[OF P sub elt vol_side])
  have one: "1 \<le> ?v" by (rule G.vol_pos) (use U s P in blast)+
  have whole: "?v \<le> ?T" by (rule G.vol_mono[OF _ P]) (use U s in blast)
  have fuel: "?T \<le> ?v*2^bits ?T"
    using less_two_power_bits[of ?T] mult_le_mono1[OF one, of "2^bits ?T"]
    by (simp only: mult_1; arith)
  have same: "cap_run P U W s = C.run (Suc (bits ?T)) ?v" by (simp add: cap_run_def C.run_def)
  obtain r last n where run: "cap_run P U W s = (Some r,last,n)" and hit: "C.result last = Some r"
    and bill: "last \<le> ?T" "n+2*?v \<le> 6*last"
    "\<forall>out A B Z. r = Band_Cut out A B Z \<longrightarrow> last \<le> max ?v (2*(2 * G.vol B))"
    using C.run_post[OF one whole fuel] unfolding same[symmetric] by blast
  have pick: "cap_budget_trial P U W s = r" by (simp add: cap_budget_trial_def run)
  show "cap_spent P U W s \<le> 6*?T" using bill(1,2) unfolding run by (simp only: snd_conv; arith)
  show "cap_budget_trial P U W s = Band_Cut out A B Z \<Longrightarrow> cap_spent P U W s \<le> 24*G.vol B"
  proof -
    assume win: "cap_budget_trial P U W s = Band_Cut out A B Z"
    have cut: "r = Band_Cut out A B Z" using win pick by simp
    have full: "cap_full P out (if out then U else W) s = Side_Light A B Z"
      using C.valid_answer(2)[of last out A B Z] hit at[of out] by (simp add: cut)
    have tr: "cap_trial (G.vol P) (points out (if out then U else W) s) = Some (A,B,Z)"
      by (rule cap_full_trial(1)[OF P sub elt full])
    have inc: "s\<in>A" "A\<subseteq>B" "B\<subseteq>(if out then U else W)"
      using cap_direction[OF sub[of out] P elt[of out], of out] by (simp_all only: tr option.case prod.case; blast)+
    have "?v \<le> G.vol B" by (rule G.vol_mono) (use inc sub[of out] P in blast)+
    then show ?thesis using bill(2) bill(3)[rule_format, OF cut] unfolding run
      by (simp only: snd_conv; arith)
  qed
  show "cap_budget_trial P U W s = Band_Cut out A B Z \<Longrightarrow> cap_full P out (if out then U else W) s = Side_Light A B Z"
    using C.valid_answer(2)[of last out A B Z] hit at[of out] by (simp add: pick)
  show "cap_budget_trial P U W s = Band_Heavy \<Longrightarrow> cap_full P True U s = Side_Heavy \<and> cap_full P False W s = Side_Heavy"
    using C.valid_answer(1)[of last] hit at[of True] at[of False] by (simp add: pick)
qed

definition cap_ok :: "nat set \<Rightarrow> (nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat band_trial) \<Rightarrow> bool" where
  "cap_ok P tr \<longleftrightarrow> (\<forall>U W s. U\<subseteq>P \<longrightarrow> W\<subseteq>P \<longrightarrow> s\<in>U\<inter>W \<longrightarrow>
     (tr U W s = Band_Heavy \<longrightarrow> divider.large_balls P s) \<and>
     (\<forall>out A B Z. tr U W s = Band_Cut out A B Z \<longrightarrow>
      s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c cap_skin U B (U-A) else padded_split E c cap_skin W (W-A) B) \<and>
      (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> Z = band cap_peel h r (if out then U else W))))"

lemma cap_ok_cases:
  assumes ok: "cap_ok P tr" and U: "U\<subseteq>P" "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  shows "tr U W s = Band_Heavy \<Longrightarrow> divider.large_balls P s"
    "tr U W s = Band_Cut out A B Z \<Longrightarrow>
      s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c cap_skin U B (U-A) else padded_split E c cap_skin W (W-A) B) \<and>
      (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> Z = band cap_peel h r (if out then U else W))"
proof -
  note all = ok[unfolded cap_ok_def, rule_format, OF U s]
  show "tr U W s = Band_Heavy \<Longrightarrow> divider.large_balls P s" by (rule mp[OF conjunct1[OF all]])
  show "tr U W s = Band_Cut out A B Z \<Longrightarrow>
      s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c cap_skin U B (U-A) else padded_split E c cap_skin W (W-A) B) \<and>
      (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> Z = band cap_peel h r (if out then U else W))"
    by (rule conjunct2[OF all, rule_format])
qed

theorem cap_budget_ok:
  assumes P: "P\<subseteq>V"
  shows "cap_ok P (cap_budget_trial P)"
  unfolding cap_ok_def
proof (intro allI impI, rule conjI)
  fix U W s assume U: "U\<subseteq>P" and W: "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  have u: "s\<in>U" "s\<in>W" using s by auto
  show "cap_budget_trial P U W s = Band_Heavy \<longrightarrow> divider.large_balls P s"
  proof
    assume h: "cap_budget_trial P U W s = Band_Heavy"
    have hv: "cap_full P True U s = Side_Heavy" "cap_full P False W s = Side_Heavy"
      using cap_measured(4)[OF P U W s h] by blast+
    have n: "cap_trial (G.vol P) (points True U s) = None" "cap_trial (G.vol P) (points False W s) = None"
      using cap_full_trial(2)[OF P U u(1) hv(1)] cap_full_trial(2)[OF P W u(2) hv(2)] by blast+
    have o: "G.vol P\<le>8*G.vol (divider.ball P s True)" using cap_direction[OF U P u(1), of True] by (simp only: n(1) option.case)
    have i: "G.vol P\<le>8*G.vol (divider.ball P s False)" using cap_direction[OF W P u(2), of False] by (simp only: n(2) option.case)
    show "divider.large_balls P s" using o i by (intro allI, rename_tac out, case_tac out) auto
  qed
next
  fix U W s assume U: "U\<subseteq>P" and W: "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  show "\<forall>out A B Z. cap_budget_trial P U W s = Band_Cut out A B Z \<longrightarrow>
      s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c cap_skin U B (U-A) else padded_split E c cap_skin W (W-A) B) \<and>
      (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> Z = band cap_peel h r (if out then U else W))"
  proof (intro allI impI)
    fix out A B Z assume cut: "cap_budget_trial P U W s = Band_Cut out A B Z"
    let ?side = "if out then U else W"
    have sub: "?side\<subseteq>P" and elt: "s\<in>?side" using U W s by auto
    have full: "cap_full P out ?side s = Side_Light A B Z" by (rule cap_measured(3)[OF P U W s cut])
    have tr: "cap_trial (G.vol P) (points out ?side s) = Some (A,B,Z)" by (rule cap_full_trial(1)[OF P sub elt full])
    show "s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c cap_skin U B (U-A) else padded_split E c cap_skin W (W-A) B) \<and>
      (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> Z = band cap_peel h r (if out then U else W))"
      using cap_direction[OF sub P elt, of out] by (simp only: tr option.case prod.case; cases out; simp)
  qed
qed

fun cap_allowance where
  "cap_allowance P cs U W =
    (if 4*G.vol U\<le>3*G.vol P \<or> 4*G.vol W\<le>3*G.vol P then 0
     else case cs of [] \<Rightarrow> 0 | s#ss \<Rightarrow>
       if s\<notin>U\<inter>W then cap_allowance P ss U W
       else cap_spent P U W s+(case cap_budget_trial P U W s of Band_Heavy \<Rightarrow> 2*G.vol P
        | Band_Cut out A B Z \<Rightarrow> (if out then cap_allowance P ss (U-A) W else cap_allowance P ss U (W-A))))"

declare cap_allowance.simps[simp del]

lemma cap_allowance_bound:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" "W\<subseteq>P"
  shows "cap_allowance P cs U W \<le> 26*(G.vol U+G.vol W)+8*G.vol P"
  using U
proof (induction cs arbitrary: U W)
  case Nil then show ?case by (subst cap_allowance.simps) simp
next
  case (Cons s cs)
  define K where "K = (26::nat)"
  show ?case unfolding K_def[symmetric]
  proof (cases "4*G.vol U\<le>3*G.vol P \<or> 4*G.vol W\<le>3*G.vol P")
    case True then show "cap_allowance P (s#cs) U W \<le> K*(G.vol U+G.vol W)+8*G.vol P"
      by (subst cap_allowance.simps) simp
  next
    case cont: False
    show "cap_allowance P (s#cs) U W \<le> K*(G.vol U+G.vol W)+8*G.vol P"
    proof (cases "s\<in>U\<inter>W")
      case False
      have "cap_allowance P (s#cs) U W = cap_allowance P cs U W"
        by (subst cap_allowance.simps) (simp only: if_not_P[OF cont] list.case if_P[OF False])
      then show ?thesis using Cons.IH[OF Cons.prems] by (simp add: K_def)
    next
      case s: True
      note spent = cap_measured[OF P Cons.prems s]
      show ?thesis
      proof (cases "cap_budget_trial P U W s")
        case Band_Heavy
        have "cap_allowance P (s#cs) U W = cap_spent P U W s + 2*G.vol P"
          by (subst cap_allowance.simps) (use cont s Band_Heavy in simp)
        then show ?thesis using spent(1) by simp
      next
        case cut: (Band_Cut out A B Z)
        note ok = cap_budget_ok[OF P]
        note a = cap_ok_cases(2)[OF ok Cons.prems s cut]
        let ?side = "if out then U else W"
        have sub: "A\<subseteq>?side" "?side\<subseteq>V" using a Cons.prems P by (auto split: if_splits)
        have gain: "24*G.vol B\<le>25*G.vol A" by (rule integer_light_pad[OF G.vol_le[OF P] G.L_pos]) (use a in blast)
        have budget: "cap_spent P U W s \<le> K*G.vol A"
          using spent(2)[OF cut] gain unfolding K_def by arith
        have diff: "G.vol (?side-A)=G.vol ?side-G.vol A" by (rule G.vol_diff[OF sub])
        have le: "G.vol A\<le>G.vol ?side" by (rule G.vol_mono[OF sub])
        have lt: "U-A\<subseteq>P" "W-A\<subseteq>P" using Cons.prems by auto
        note lo = Cons.IH[OF lt(1) Cons.prems(2), folded K_def] and hi = Cons.IH[OF Cons.prems(1) lt(2), folded K_def]
        have balance: "G.vol(?side-A)+G.vol A=G.vol ?side" using diff le by arith
        have eq: "cap_allowance P (s#cs) U W=cap_spent P U W s+
          (if out then cap_allowance P cs (U-A) W else cap_allowance P cs U (W-A))"
          by (subst cap_allowance.simps) (use cont s cut in simp)
        show ?thesis
        proof (cases out)
          case True
          have bal: "G.vol(U-A)+G.vol A=G.vol U" using balance by (simp only: True if_True)
          have "K*(G.vol U+G.vol W) = K*G.vol A + K*(G.vol(U-A)+G.vol W)" unfolding bal[symmetric] by (simp only: distrib_left add_ac)
          then show ?thesis using eq budget lo True by simp
        next
          case False
          have bal: "G.vol(W-A)+G.vol A=G.vol W" using balance by (simp only: False if_False)
          have "K*(G.vol U+G.vol W) = K*G.vol A + K*(G.vol U+G.vol(W-A))" unfolding bal[symmetric] by (simp only: distrib_left add_ac)
          then show ?thesis using eq budget hi False by simp
        qed
      qed
    qed
  qed
qed

corollary cap_total:
  "P\<subseteq>V \<Longrightarrow> cap_allowance P (sorted_list_of_set P) P P \<le> 60*G.vol P"
  using cap_allowance_bound[where cs="sorted_list_of_set P" and P=P and U=P and W=P] by (simp add: algebra_simps)

end

end
