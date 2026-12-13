section \<open>Promoting the next minimum\<close>
theory Veb_Min
  imports Veb_Insert
begin

lemma vindex_min:
  fixes w :: nat
  assumes fin: "finite S" and ne: "S \<noteq> {}"
  shows "Min (vindex w S) = Min S div vbase w"
proof -
  have f: "finite (vindex w S)" using fin by (simp add: vindex_def)
  have m: "Min S div vbase w \<in> vindex w S" using Min_in[OF fin ne] unfolding vindex_def by blast
  show ?thesis
  proof (rule antisym[OF Min_le[OF f m]])
    obtain x where "x \<in> S" "Min (vindex w S) = x div vbase w"
      using Min_in[OF f] m unfolding vindex_def by blast
    then show "Min S div vbase w \<le> Min (vindex w S)"
      using div_le_mono[OF Min_le[OF fin, of x], of "vbase w"] by simp
  qed
qed

lemma vcluster_min:
  fixes w :: nat
  assumes fin: "finite S" and ne: "S \<noteq> {}"
  defines "i \<equiv> Min S div vbase w"
  shows "Min S mod vbase w \<in> vcluster w S i"
    "Min (vcluster w S i) = Min S mod vbase w"
proof -
  have f: "finite (vcluster w S i)" unfolding vcluster_def by simp
  have m: "Min S mod vbase w \<in> vcluster w S i"
    using Min_in[OF fin ne] by (simp add: vcluster_def i_def div_mult_mod_eq)
  show "Min S mod vbase w \<in> vcluster w S i" by (rule m)
  show "Min (vcluster w S i) = Min S mod vbase w"
  proof (rule antisym[OF Min_le[OF f m]])
    have "Min (vcluster w S i) \<in> vcluster w S i" using Min_in[OF f] m by blast
    then have "Min S \<le> i*vbase w + Min (vcluster w S i)"
      by (intro Min_le[OF fin]) (simp add: vcluster_def)
    then show "Min S mod vbase w \<le> Min (vcluster w S i)"
      using div_mult_mod_eq[of "Min S" "vbase w"] unfolding i_def by linarith
  qed
qed

lemma vremove_min:
  fixes w :: nat
  assumes fin: "finite S" and ne: "S \<noteq> {}"
  defines "i \<equiv> Min S div vbase w"
  shows "r \<noteq> i \<Longrightarrow> vcluster w (vrest S) r = vcluster w S r"
    "vcluster w (vrest S) i = vrest (vcluster w S i)"
    "vindex w (vrest S) = (if vrest (vcluster w S i) = {} then vrest (vindex w S) else vindex w S)"
proof -
  have m: "Min S \<in> S" by (rule Min_in[OF fin ne])
  have add: "insert (Min S) (vrest S) = S" using m by blast
  have result: "vcluster w S j = (if j=i then insert (Min S mod vbase w) (vcluster w (vrest S) j)
       else vcluster w (vrest S) j)" for j
    using vcluster_insert[of w "Min S" "vrest S" j] by (simp only: add i_def)
  show "r \<noteq> i \<Longrightarrow> vcluster w (vrest S) r = vcluster w S r" using result[of r] by simp
  have drop: "Min S mod vbase w \<notin> vcluster w (vrest S) i"
    by (simp add: vcluster_def i_def div_mult_mod_eq)
  have child: "vcluster w (vrest S) i = vrest (vcluster w S i)"
    using result[of i] drop vcluster_min(2)[OF fin ne, where w=w, folded i_def] by (simp only: if_P[OF refl]; blast)
  show "vcluster w (vrest S) i = vrest (vcluster w S i)" by (rule child)
  have old: "vindex w S = insert i (vindex w (vrest S))"
    using vindex_insert[of w "Min S" "vrest S"] by (simp only: add i_def)
  have idx: "Min (vindex w S) = i" unfolding i_def by (rule vindex_min[OF fin ne])
  have test: "i \<in> vindex w (vrest S) \<longleftrightarrow> vrest (vcluster w S i) \<noteq> {}"
    by (simp only: vindex_iff child)
  show "vindex w (vrest S) = (if vrest (vcluster w S i) = {} then vrest (vindex w S) else vindex w S)"
    using old idx test by (auto split: if_splits)
qed

definition valone :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "valone z p w x a = (if w=1 then a!(p+(1-x))=z else vfirst z (Suc p) (vhi w) a = z)"

lemma valone_test:
  assumes rep: "vrep z p w S a" and ne: "S \<noteq> {}"
  shows "valone z p w (Min S) a \<longleftrightarrow> vrest S = {}"
proof (cases "w=1")
  case True
  have sets: "S={0} \<or> S={1} \<or> S={0,1}"
    using vrep_data(4)[OF rep] ne unfolding True by (simp add: numeral_2_eq_2 lessThan_Suc; blast)
  show ?thesis using sets rep unfolding True vrep_one
    by (elim disjE) (auto simp: valone_def)
next
  case False
  have w: "1 < w" using False vrep_data(1)[OF rep] by arith
  show ?thesis by (simp only: valone_def if_not_P[OF False] vrep_empty_iff[OF vrep_big(2)[OF rep w]] vindex_def image_is_empty)
qed

end
