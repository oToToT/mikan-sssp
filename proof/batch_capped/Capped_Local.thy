section \<open>Capping growth in a single-center search\<close>
theory Capped_Local
  imports "Mikan_Batch_Grids.Grid_Scale" "Mikan_Batch_RAM.Batch_Reader"
begin

abbreviation "local_pick L T G s n \<equiv> capped_pick L T G s (\<lambda>q. (T+7) div 8 \<le> q) n"

lemma local_pick_light:
  assumes ch: "local_pick L T G s n = Some (Light_Cut k i)"
  shows "s (4*G*Suc k) \<le> 2 * s (4*G*k)" "k < n" "4*G*k+G \<le> i" "i < 4*G*k+3*G"
proof -
  let ?p = "\<lambda>j. (T+7) div 8 \<le> s (4*G*Suc j) \<or> capped_block L T G s j"
  obtain j where fj: "List.find ?p [0..<n] = Some j" and bj: "block_of (Light_Cut k i) = j"
    and jn: "j < n" and hv: "(T+7) div 8 \<le> s (4*G*Suc j) \<longrightarrow> Light_Cut k i = Heavy_Block j"
    and lt: "\<not> (T+7) div 8 \<le> s (4*G*Suc j) \<longrightarrow> (\<exists>i'. List.find (band_cut_test L T G s)
       [4*G*j+G..<4*G*j+3*G] = Some i' \<and> Light_Cut k i = Light_Cut j i')"
    by (rule batch_pick_parts[OF ch])
  have kj: "k = j" using bj by (simp add: block_of_def)
  have nh: "\<not> (T+7) div 8 \<le> s (4*G*Suc j)" using hv by simp
  have "?p j" using fj by (auto simp: find_Some_iff)
  then show "s (4*G*Suc k) \<le> 2 * s (4*G*k)" unfolding kj using nh capped_block_def by blast
  show "k < n" using jn kj by simp
  have "List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i" using lt nh kj by auto
  then show "4*G*k+G \<le> i" "i < 4*G*k+3*G" by (auto dest: find_Some_iff[THEN iffD1])
qed

context separate_grids
begin

lemma local_pick_total:
  fixes s :: "nat \<Rightarrow> nat"
  assumes T: "T \<le> 2^L" and pos: "0 < s 0" and mono: "\<And>i. s i \<le> s (Suc i)"
  shows "\<exists>z. local_pick L T G0 s N0 = Some z \<and> (case z of
      Heavy_Block k \<Rightarrow> k<N0 \<and> (T+7) div 8 \<le> s (4*G0*Suc k)
    | Light_Cut k i \<Rightarrow> k<N0 \<and> s (4*G0*Suc k) < (T+7) div 8 \<and>
        4*G0*k+G0 \<le> i \<and> i < 4*G0*k+3*G0 \<and> band_cut_test L T G0 s i)"
proof -
  have eq: "(2::nat)^(8*b) = L" by (simp only: power_mult[symmetric] mult.commute)
  have room: "capped_count L G0 (8*b) \<le> N0" by simp
  have start: "T \<le> s 0 * 2^(2^(8*b))" unfolding eq
    by (rule order_trans[OF T]) (use mult_le_mono1[of 1 "s 0" "2^L"] pos in simp)
  have hv: "(T+7) div 8 \<le> q" if "T \<le> 2*q" for q
    using that by (simp flip: less_Suc_eq_le add: div_less_iff_less_mult; arith)
  obtain z where choice: "local_pick L T G0 s N0 = Some z" and spec:
    "case z of Heavy_Block k \<Rightarrow> k<N0 \<and> (T+7) div 8 \<le> s (4*G0*Suc k)
    | Light_Cut k i \<Rightarrow> k<N0 \<and> \<not> (T+7) div 8 \<le> s (4*G0*Suc k) \<and>
        4*G0*k+G0 \<le> i \<and> i < 4*G0*k+3*G0 \<and> band_cut_test L T G0 s i \<and>
        s (4*G0*Suc k) \<le> 2 * s i"
    using capped_pick_total[where s=s and heavy="\<lambda>q. (T+7) div 8 \<le> q",
      OF _ _ pos mono start room hv] by auto
  show ?thesis by (intro exI[of _ z] conjI choice) (use spec in \<open>cases z; simp_all\<close>)
qed

end

context band_csr
begin

sublocale Gr: separate_grids b by (rule separate_grids.intro[OF b_pos])

abbreviation "cap_shells \<equiv> 4*Gr.G0*Gr.N0"
abbreviation "cap_rad \<equiv> grid D cap_shells"
abbreviation "cap_peel \<equiv> D*Gr.G0 div cap_shells"

abbreviation cap_choice where
  "cap_choice T ps \<equiv> local_pick L T Gr.G0 (\<lambda>i. prefix_weight mass ps (cap_rad i)) Gr.N0"

definition cap_read where
  "cap_read T ps stop_at = (case cap_choice T ps of
      None \<Rightarrow> Side_More
    | Some z \<Rightarrow> if inc_le stop_at (int (cap_rad (block_end Gr.G0 z))) then Side_More else
        (case z of Heavy_Block k \<Rightarrow> Side_Heavy
         | Light_Cut k i \<Rightarrow> Side_Light (prefix_ball ps (cap_rad i)) (prefix_ball ps (cap_rad (Suc i)))
             (prefix_band ps (cap_rad i) cap_peel)))"

abbreviation "cap_full P out U s \<equiv> cap_read (G.vol P) (points out U s) None"
abbreviation "cap_side P out U s bud \<equiv> cap_read (G.vol P) (qrec out U s bud) (qcut out U s bud)"

lemma cap_rad_le: "i \<le> cap_shells \<Longrightarrow> cap_rad i \<le> D"
  by (rule grid_cap)

lemma cap_full_choice:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" and s: "s\<in>U"
  obtains z where "local_pick L (G.vol P) Gr.G0 (\<lambda>i. prefix_weight mass (points out U s) (cap_rad i)) Gr.N0 = Some z"
    "block_end Gr.G0 z \<le> cap_shells"
proof -
  have UV: "U\<subseteq>V" using U P by blast
  interpret S: settled_balls E c U s out D mass "points out U s" by (rule divider.traces[OF UV s])
  let ?s = "\<lambda>i. prefix_weight mass (points out U s) (cap_rad i)"
  have mono: "?s i \<le> ?s (Suc i)" for i by (rule prefix_weight_mono[OF grid_mono[where D=D and k=cap_shells]]) simp
  have sv: "?s 0 = G.vol (S.ball (cap_rad 0))"
    using S.prefix_facts(2)[of "cap_rad 0"] cap_rad_le[of 0] by (simp add: G.vol_def)
  have pos: "0 < ?s 0" using sv S.center_mass[of "cap_rad 0"] by (simp add: G.vol_def)
  have T: "G.vol P \<le> 2^L" by (rule G.vol_le[OF P])
  obtain z where ch: "local_pick L (G.vol P) Gr.G0 ?s Gr.N0 = Some z"
    using Gr.local_pick_total[OF T[unfolded L_band] pos mono] unfolding L_band by blast
  have "block_of z < Gr.N0" by (rule batch_pick_parts[OF ch]) simp
  then have "block_end Gr.G0 z \<le> cap_shells" unfolding block_end_def by (intro mult_le_mono2) simp
  then show ?thesis using that ch by blast
qed

lemma cap_side_facts:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" and s: "s\<in>U"
  shows "cap_full P out U s \<noteq> Side_More"
    "cap_side P out U s bud \<noteq> Side_More \<Longrightarrow> cap_side P out U s bud = cap_full P out U s"
    "G.vol U \<le> bud \<Longrightarrow> cap_side P out U s bud = cap_full P out U s"
    "cap_side P out U s bud = Side_More \<Longrightarrow> cap_full P out U s = Side_Light A B Z \<Longrightarrow> bud < 2 * G.vol B"
proof -
  have UV: "U\<subseteq>V" using U P by blast
  interpret Q: queue_view N "st out" "to out" "eid out" cst U mass s D arrange E c out by (rule view[OF UV s])
  interpret F: settled_balls E c U s out D mass "points out U s" by (rule Q.points_correct(1))
  let ?T = "G.vol P" and ?ps = "points out U s" and ?qs = "qrec out U s bud" and ?cut = "qcut out U s bud"
  let ?f = "\<lambda>i. prefix_weight mass ?ps (cap_rad i)" and ?g = "\<lambda>i. prefix_weight mass ?qs (cap_rad i)"
  obtain z where fz: "local_pick L ?T Gr.G0 ?f Gr.N0 = Some z" and ze: "block_end Gr.G0 z \<le> cap_shells"
    by (rule cap_full_choice[OF P U s])
  have rad: "cap_rad j \<le> 2*D" if "j \<le> cap_shells" for j using cap_rad_le[OF that] by simp
  text \<open>Below the stopping layer the prefix and the complete trace agree.\<close>
  have agree: "?g j = ?f j \<and> prefix_ball ?qs (cap_rad j) = prefix_ball ?ps (cap_rad j)"
    if j: "j \<le> e" and e: "e \<le> cap_shells" and ok: "\<not> inc_le ?cut (int (cap_rad e))" for j e
  proof -
    have le: "cap_rad j \<le> cap_rad e" by (rule grid_mono[where D=D and k=cap_shells, OF j])
    have okj: "\<not> inc_le ?cut (int (cap_rad j))" using ok inc_le_mono[of ?cut "int (cap_rad j)" "int (cap_rad e)"] le by auto
    note t = trace_agree[OF UV s rad[OF order_trans[OF j e]] okj]
    show ?thesis using t by simp
  qed
  have band_agree: "prefix_band ?qs (cap_rad i) cap_peel = prefix_band ?ps (cap_rad i) cap_peel"
    if i: "i + Gr.G0 \<le> e" and e: "e \<le> cap_shells" and ok: "\<not> inc_le ?cut (int (cap_rad e))" for i e
  proof -
    have w: "cap_rad i + cap_peel \<le> cap_rad e" using grid_step[of D cap_shells i Gr.G0] grid_mono[where D=D and k=cap_shells, OF i] by linarith
    have ok1: "\<not> inc_le ?cut (int (cap_rad i + cap_peel))" using ok inc_le_mono[of ?cut "int (cap_rad i + cap_peel)" "int (cap_rad e)"] w by auto
    have le2: "int (cap_rad i - cap_peel) \<le> int (cap_rad i + cap_peel)" by (subst of_nat_le_iff) simp
    have ok2: "\<not> inc_le ?cut (int (cap_rad i - cap_peel))" using ok1 inc_le_mono[OF _ le2] by blast
    have r1: "cap_rad i + cap_peel \<le> 2*D" using w cap_rad_le[OF e] by linarith
    have r2: "cap_rad i - cap_peel \<le> 2*D" using r1 by linarith
    show ?thesis unfolding prefix_band_def using trace_agree(1)[OF UV s r1 ok1] trace_agree(1)[OF UV s r2 ok2] by simp
  qed
  text \<open>A light answer of the complete search.\<close>
  have light_parts: "\<exists>k i. z = Light_Cut k i \<and> A = prefix_ball ?ps (cap_rad i) \<and> B = prefix_ball ?ps (cap_rad (Suc i)) \<and>
      Z = prefix_band ?ps (cap_rad i) cap_peel" if "cap_full P out U s = Side_Light A B Z"
    using that fz by (cases z) (auto simp: cap_read_def inc_le_def)
  have full_eq: "cap_full P out U s = (case z of Heavy_Block k \<Rightarrow> Side_Heavy
      | Light_Cut k i \<Rightarrow> Side_Light (prefix_ball ?ps (cap_rad i)) (prefix_ball ?ps (cap_rad (Suc i))) (prefix_band ?ps (cap_rad i) cap_peel))"
    using fz by (simp add: cap_read_def inc_le_def)
  show "cap_full P out U s \<noteq> Side_More" unfolding full_eq by (cases z) simp_all
  text \<open>If the prefix decides, it decides as the complete search.\<close>
  have decided: "cap_side P out U s bud = cap_full P out U s"
    if ok: "\<not> inc_le ?cut (int (cap_rad (block_end Gr.G0 z)))"
  proof -
    have same: "?g j = ?f j" if "j \<le> 4*Gr.G0*Suc (block_of z)" for j
      using agree[OF that[folded block_end_def] ze ok] by blast
    have gz: "local_pick L ?T Gr.G0 ?g Gr.N0 = Some z" by (rule batch_pick_local[OF fz same])
    show ?thesis
    proof (cases z)
      case (Heavy_Block k) then show ?thesis using gz ok fz by (simp add: cap_read_def inc_le_def)
    next
      case (Light_Cut k i)
      note ki = local_pick_light[OF fz[unfolded Light_Cut]]
      have e: "block_end Gr.G0 z = 4*Gr.G0*Suc k" by (simp add: block_end_def block_of_def Light_Cut)
      have i1: "i \<le> block_end Gr.G0 z" "Suc i \<le> block_end Gr.G0 z" "i + Gr.G0 \<le> block_end Gr.G0 z" using ki(4) e by simp_all
      have balls: "prefix_ball ?qs (cap_rad i) = prefix_ball ?ps (cap_rad i)"
        "prefix_ball ?qs (cap_rad (Suc i)) = prefix_ball ?ps (cap_rad (Suc i))"
        using agree[OF i1(1) ze ok] agree[OF i1(2) ze ok] by blast+
      have bnd: "prefix_band ?qs (cap_rad i) cap_peel = prefix_band ?ps (cap_rad i) cap_peel" by (rule band_agree[OF i1(3) ze ok])
      show ?thesis using gz ok fz balls bnd by (simp add: cap_read_def inc_le_def Light_Cut)
    qed
  qed
  show "cap_side P out U s bud \<noteq> Side_More \<Longrightarrow> cap_side P out U s bud = cap_full P out U s"
  proof -
    assume nm: "cap_side P out U s bud \<noteq> Side_More"
    obtain y where gy: "local_pick L ?T Gr.G0 ?g Gr.N0 = Some y" and oky: "\<not> inc_le ?cut (int (cap_rad (block_end Gr.G0 y)))"
      using nm by (auto simp: cap_read_def split: option.splits if_splits)
    have ye: "block_end Gr.G0 y \<le> cap_shells"
    proof -
      have "block_of y < Gr.N0" by (rule batch_pick_parts[OF gy]) simp
      then show ?thesis unfolding block_end_def by (intro mult_le_mono2) simp
    qed
    have same: "?f j = ?g j" if "j \<le> 4*Gr.G0*Suc (block_of y)" for j
      using agree[OF that[folded block_end_def] ye oky] by simp
    have "local_pick L ?T Gr.G0 ?f Gr.N0 = Some y" by (rule batch_pick_local[OF gy same])
    then have "y = z" using fz by simp
    then show ?thesis using decided oky by simp
  qed
  show "G.vol U \<le> bud \<Longrightarrow> cap_side P out U s bud = cap_full P out U s"
  proof -
    assume cap: "G.vol U \<le> bud"
    have "?cut = None" by (rule Q.budget_at_cap) (use cap in \<open>simp add: G.vol_def\<close>)
    then show ?thesis by (intro decided) (simp add: inc_le_def)
  qed
  assume more: "cap_side P out U s bud = Side_More" and light: "cap_full P out U s = Side_Light A B Z"
  obtain k i where z: "z = Light_Cut k i" and AB: "A = prefix_ball ?ps (cap_rad i)" "B = prefix_ball ?ps (cap_rad (Suc i))"
    using light_parts[OF light] by blast
  note ki = local_pick_light[OF fz[unfolded z]]
  let ?e = "4*Gr.G0*Suc k"
  have e: "block_end Gr.G0 z = ?e" by (simp add: block_end_def block_of_def z)
  have hit: "inc_le ?cut (int (cap_rad ?e))"
  proof (rule ccontr)
    assume "\<not> inc_le ?cut (int (cap_rad ?e))"
    then have "cap_side P out U s bud = cap_full P out U s" using decided e by simp
    then show False using more light by simp
  qed
  obtain a where cut: "?cut = Some a" "a \<le> int (cap_rad ?e)" using hit unfolding inc_le_def by blast
  have I: "Q.Q.binv bud (Q.start bud)" by (rule Q.Q.binit) simp_all
  obtain lab seen h ps' bud' where zs: "Q.settled bud = (lab,seen,h,ps',bud',Some a)" using cut(1) by (cases "Q.settled bud") auto
  have less: "bud < Q.Q.layer_volume a" by (rule Q.Q.queue_stopped_layer[OF I]) (simp only: Q.budget_post(1) zs)
  have ee: "?e \<le> cap_shells" using ze e by simp
  have re: "cap_rad ?e \<le> 2*D" by (rule rad[OF ee])
  have mono_layer: "Q.Q.layer_volume a \<le> Q.Q.layer_volume (int r)" if "a \<le> int r" for r
  proof -
    have "nat a \<le> r" using that by (simp add: nat_le_iff)
    then show ?thesis unfolding Q.Q.layer_volume_def
      by (intro sum_mono2) (auto intro: finite_subset[of _ "{..<N}"] order_trans[OF _ enat_ord_simps(1)[THEN iffD2]])
  qed
  have larger: "Q.Q.layer_volume a \<le> Q.Q.layer_volume (int (cap_rad ?e))" by (rule mono_layer[OF cut(2)])
  have whole: "vol_pts mass (upto (int (cap_rad ?e)) ?ps) = Q.Q.layer_volume (int (cap_rad ?e))"
    by (rule Q.Q.complete_layer_volume[OF Q.full_post]) (use re in \<open>simp_all add: inc_le_def\<close>)
  have fe: "bud < ?f ?e" using less larger whole by (simp add: prefix_weight_def)
  note grow = ki(1)
  have mono: "?f (4*Gr.G0*k) \<le> ?f (Suc i)" by (rule prefix_weight_mono[OF grid_mono[where D=D and k=cap_shells]]) (use ki(3) in simp)
  have si: "Suc i \<le> cap_shells" using ki(4) ee by simp
  have vb: "?f (Suc i) = G.vol B" using F.prefix_facts[OF rad[OF si]] AB(2) by (simp add: G.vol_def)
  have "2 * ?f (4*Gr.G0*k) \<le> 2 * G.vol B" by (rule mult_le_mono2) (use mono vb in simp)
  then show "bud < 2 * G.vol B" using fe grow by linarith
qed

end
end
