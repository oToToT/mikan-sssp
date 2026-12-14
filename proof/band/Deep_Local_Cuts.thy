section \<open>Cut heights in the computed residual split\<close>
theory Deep_Local_Cuts
  imports Deep_Layout
begin

lemma deep_plan_ok_weaken:
  assumes "deep_plan_ok E c w Q plan" "t \<le> w"
  shows "deep_plan_ok E c t Q plan"
  using assms by (induction plan arbitrary: Q) auto

text \<open>Record the chosen heights and radii along with the cover.
  When a later trial returns a heavy center, the earlier light cuts
  play no role. If a side wins, retain exactly its cuts and put the
  padded child on the side indicated by the search direction.\<close>

fun attach_cut where
  "attach_cut d None plan = plan"
| "attach_cut d (Some (h,r,out,p)) plan =
    (if out then Deep_Cut h r True p (Deep_Leaf d) plan
     else Deep_Cut h r False p plan (Deep_Leaf d))"

fun attach_side where
  "attach_side d out triple pick (Band_Center s,plan) = (Band_Center s,plan)"
| "attach_side d out triple pick (Band_Side side xs R,plan) =
     (join_cut out triple (Band_Side side xs R), if out = side then attach_cut d pick plan else plan)"

lemma deep_division_grid:
  fixes d :: nat
  shows "d div 64 \<le> d div 32" "16*(d div 32) \<le> d"
proof -
  show "d div 64 \<le> d div 32" by (rule div_le_mono2) simp_all
  have "16*(d div 32) \<le> 32*(d div 32)" by (rule mult_le_mono1) simp
  also have "\<dots> \<le> d" using div_times_less_eq_dividend[of d 32] by (simp add: mult.commute)
  finally show "16*(d div 32) \<le> d" .
qed

primrec flat_division where
  "flat_division local_cut volume depth_bits M d 0 = (\<lambda>Q. Deep_Leaf d)"
| "flat_division local_cut volume depth_bits M d (Suc k) = (\<lambda>Q.
    if 2^depth_bits*volume Q \<le> M then Deep_Leaf d
    else graft_deep (\<lambda>K e. if e < d then Deep_Leaf e else flat_division local_cut volume depth_bits M d k K)
      Q (local_cut Q))"

context band_csr
begin

fun frontier_child where
  "frontier_child diam (K,q) = (K, if q = None then diam else diam div 2)"

end

end
