section \<open>Collecting local residual cuts in two directions\<close>
theory Local_Division
  imports Residual
begin

locale settled_balls =
  fixes E :: "(nat \<times> nat) set" and c :: "nat \<Rightarrow> nat \<Rightarrow> int"
    and U :: "nat set" and s :: nat and outward :: bool and D :: nat
    and mass :: "nat list" and pts :: "helem list"
  assumes point: "s\<in>U" "0<mass!s" and finite: "finite U"
    and distinct: "distinct (map snd pts)"
    and prefix: "\<And>r. r\<le>2*D \<Longrightarrow> set (map snd (upto (int r) pts)) = oriented_ball E c U s outward r"
begin

abbreviation "ball r \<equiv> oriented_ball E c U s outward r"
abbreviation "vol A \<equiv> sum ((!) mass) A"
abbreviation "part k \<equiv> set (map snd (take k pts))"

lemma prefix_mass: "vol_pts mass (upto (int r) pts) = vol (ball r)" if "r\<le>2*D"
proof -
  define xs where "xs = upto (int r) pts"
  have cut: "xs @ dropWhile (\<lambda>(k,v). k\<le>int r) pts=pts" by (simp add: xs_def upto_def)
  have dist: "distinct (map snd xs)" using distinct by (subst (asm) cut[symmetric]) simp
  have "vol_pts mass xs = sum_list (map ((!) mass) (map snd xs))"
    by (simp add: vol_pts_def comp_def case_prod_unfold)
  also have "\<dots> = vol (set (map snd xs))" by (rule sum_list_distinct_conv_sum_set[OF dist])
  finally show ?thesis by (simp only: xs_def prefix[OF that])
qed

lemma ball_mono: "r\<le>r' \<Longrightarrow> ball r \<subseteq> ball r'" by (rule ball_radius_mono)

lemma center_mass: "0<vol (ball r)"
proof -
  have center: "s\<in>ball r" by (rule ball_contains_center[OF point(1)])
  have fin: "finite (ball r)" using finite by (simp add: oriented_ball_def)
  have "vol {s}\<le>vol (ball r)" by (rule sum_mono2[OF fin]) (use center in auto)
  then show ?thesis using point(2) by simp
qed

end

datatype 'v local_trial = Heavy_Directions | Light_Direction bool "'v set" "'v set"
datatype 'v local_cover = Heavy_Center 'v | Light_Cover bool "'v set list"

fun join_pad where
  "join_pad out B (Light_Cover side xs) = Light_Cover side
     (if out=side then if out then B#xs else xs@[B] else xs)"
| "join_pad out B (Heavy_Center s) = Heavy_Center s"

fun collect_pads where
  "collect_pads volume P trial cs U W =
   (if 4*volume U\<le>3*volume P then Some(Light_Cover True [U])
    else if 4*volume W\<le>3*volume P then Some(Light_Cover False [W])
    else case cs of [] \<Rightarrow> None | s#ss \<Rightarrow>
      if s\<notin>U\<inter>W then collect_pads volume P trial ss U W else
      case trial U W s of Heavy_Directions \<Rightarrow> Some(Heavy_Center s)
       | Light_Direction out A B \<Rightarrow>
           map_option (join_pad out B) (if out then collect_pads volume P trial ss (U-A) W else collect_pads volume P trial ss U (W-A)))"

locale local_division = G: recursion V mass L
  for V :: "'v set" and mass L +
  fixes P :: "'v set" and E :: "('v\<times>'v) set" and c :: "'v\<Rightarrow>'v\<Rightarrow>int"
    and d w :: nat and trial :: "'v set\<Rightarrow>'v set\<Rightarrow>'v\<Rightarrow>'v local_trial"
    and heavy :: "'v\<Rightarrow>bool"
  assumes P: "P\<subseteq>V" and d: "1\<le>d"
    and two_heavy: "\<And>U W s. U\<subseteq>P \<Longrightarrow> W\<subseteq>P \<Longrightarrow> s\<in>U\<inter>W \<Longrightarrow> trial U W s=Heavy_Directions \<Longrightarrow> heavy s"
    and accepted: "\<And>U W s out A B. U\<subseteq>P \<Longrightarrow> W\<subseteq>P \<Longrightarrow> s\<in>U\<inter>W \<Longrightarrow> trial U W s=Light_Direction out A B \<Longrightarrow>
      s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A < (G.vol P+7) div 8 \<and>
      G.vol B-G.vol A \<le> fraction (G.vol A) (bits (G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c w U B (U-A) else padded_split E c w W (W-A) B)"
begin

definition collect where "collect = collect_pads G.vol P trial"

abbreviation "density_at_root \<equiv> (1+log 2 (G.vol P)/(12*real L))*(1+log 2 d/(96*real L))"
abbreviation "child_price A \<equiv> Phi L (G.vol A) d"

definition side_post where
  "side_post U xs \<longleftrightarrow> padded_refinement E c w U xs \<and>
    (\<forall>B\<in>set xs. B\<subseteq>U \<and> 8*G.vol B\<le>7*G.vol P) \<and>
    sum_list (map child_price xs) \<le> real (G.vol U)*density_at_root"

fun cover_post where
  "cover_post U W (Heavy_Center s) = (s\<in>P \<and> heavy s)"
| "cover_post U W (Light_Cover out xs) = side_post (if out then U else W) xs"

end
end
