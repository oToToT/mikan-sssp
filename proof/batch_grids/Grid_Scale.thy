section \<open>A budget for a correction with two grids\<close>
theory Grid_Scale
  imports Grid_Price
begin

context separate_grids
begin

text \<open>Here work is any assignment of charges to a correction
  tree with maximal band subtrees contracted to leaves. The bound is
  conditional on the local search and copy estimates. It does not
  count the instructions of an implementation.\<close>

theorem grid_scale_price:
  fixes mass diam work R Y Z P Q D :: "'v call \<Rightarrow> real" and F :: real
  assumes F: "0 \<le> F"
    and sizes: "\<And>s. s \<in> subtrees tree \<Longrightarrow> 1 \<le> mass s \<and> log 2 (mass s) \<le> real L \<and>
      1 \<le> diam s \<and> log 2 (diam s) \<le> 3 * real L"
    and smaller: "\<And>s i. s \<in> subtrees tree \<Longrightarrow> i \<in> set (children s) \<Longrightarrow>
      mass i \<le> mass s \<and> diam i \<le> diam s"
    and cover: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      mass s \<le> sum_list (map mass (children s))"
    and conserve: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      (\<Sum>i\<leftarrow>children s. Phi (real L) (mass i) (diam i)) \<le> Phi (real L) (mass s) (diam s)"
    and leaf: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s=[] \<Longrightarrow>
      work s \<le> F * real G1 * real L * mass s"
    and costs: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      let C = (\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i)) in
        mass s \<le> 8*C \<and> real tau * R s \<le> 4*C + mass s \<and>
        Y s \<le> real G0*C/(4*real L) \<and> Z s \<le> C/(9*real L) \<and>
        P s \<le> real G1*C/(6*real L) \<and> Q s \<le> C/(12*real L) \<and>
        D s \<le> 4*128*(8*real tau)*(143/128)* mass s \<and>
        work s \<le> 513 * (merge_units (real G0) (real N0) (R s) (Y s) (Z s) +
          merge_units (real G1) (real (J1+H1)) (mass s) (P s) (Q s)) + 2*real b*(D s+32* mass s)"
  shows "tsum work tree \<le> 3 * (25283682 * real b + F) * mass tree * real x^12"
proof -
  let ?A = "25283682 * real b * real G1"
  let ?B = "F * real G1"
  have L: "1 \<le> real L" "0 < real L" "1 * real L \<le> real L" by simp_all
  have nn: "0 \<le> ?A" "0 \<le> ?B" using F by simp_all
  have "tsum work tree \<le> 3 * (?A+?B) * mass tree * real L^2/(1 * real L)"
  proof (rule deep_scale_budget[OF L(1) zero_less_one L(2,3) nn sizes smaller cover conserve leaf])
    fix s assume at: "s \<in> subtrees tree" "children s \<noteq> []"
    let ?C = "(\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i))"
    have eq: "?A * real L/(1 * real L) = ?A" by simp
    have p: "0 \<le> mass s" using sizes[OF at(1)] by linarith
    note facts = costs[OF at, unfolded Let_def]
    have price: "work s \<le> 513 * (merge_units (real G0) (real N0) (R s) (Y s) (Z s) +
          merge_units (real G1) (real (J1+H1)) (mass s) (P s) (Q s)) + 2*real b*(D s+32* mass s)"
      using facts by blast
    show "work s \<le> ?A * real L/(1 * real L) * ?C"
      unfolding eq by (rule order_trans[OF price grid_call_price[OF p]]) (use facts in blast)+
  qed
  also have "\<dots> = 3 * (?A+?B) * mass tree * real L" by (simp add: field_simps power2_eq_square)
  also have "\<dots> = 3 * (25283682 * real b + F) * mass tree * real x^12"
  proof -
    have eq: "real x^12 = real G1 * real L" by (simp add: power_add[symmetric])
    show ?thesis unfolding eq by algebra
  qed
  finally show ?thesis .
qed

end

ML \<open>
  if null (Thm_Deps.all_oracles @{thms separate_grids.grid_call_price
      separate_grids.grid_scale_price}) then ()
  else error "Unexpected oracle in the two-grid price"
\<close>
end
