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
end
