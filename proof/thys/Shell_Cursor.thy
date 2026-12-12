section \<open>Moving a cursor over the settled points of a ball\<close>
theory Shell_Cursor
  imports Split_Ball Mikan_Shared.Shell_Points
begin

text \<open>The shell rules inspect a nondecreasing sequence of integer radii.
  Compute each fractional radius without multiplying the full diameter by
  its numerator. Carry the previous prefix length and mass into the next
  search so that each settled point is consumed at most once.\<close>

definition shell_fraction where
  "shell_fraction v a b = doN {
    ASSERT (b\<noteq>0);
    q \<leftarrow> SPECc2 ''udiv'' (div) v b;
    r \<leftarrow> SPECc2 ''urem'' (mod) v b;
    ASSERT (q*a<max_snat 64);
    x \<leftarrow> SPECc2 ''mul'' (*) q a;
    ASSERT (r*a<max_snat 64);
    y \<leftarrow> SPECc2 ''mul'' (*) r a;
    z \<leftarrow> SPECc2 ''udiv'' (div) y b;
    ASSERT (x+z<max_snat 64);
    SPECc2 ''add'' (+) x z
  }"

sepref_def shell_fraction_impl is "uncurry2 shell_fraction"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding shell_fraction_def by sepref

abbreviation "fraction_charge \<equiv> Abstract_Cost.cost ''udiv'' (2::nat) + Abstract_Cost.cost ''urem'' 1 +
    Abstract_Cost.cost ''mul'' 2 + Abstract_Cost.cost ''add'' 1"

lemma shell_fraction_correct:
  assumes "0<b" "a\<le>b" "v<max_snat 64" "b*b<max_snat 64"
  shows "shell_fraction v a b \<le> SPECT (emb (\<lambda>r. r=fraction v a b) (lift_acost fraction_charge))"
proof -
  have le: "fraction v a b\<le>v" unfolding fraction_eq using div_le_mono[OF mult_le_mono2[OF assms(2), of v], of b] assms(1) by simp
  have product: "v mod b * a < max_snat 64" by (rule le_less_trans[OF mult_mono assms(4)]) (use assms in auto)
  have whole: "v div b * a < max_snat 64" and sum: "v div b*a + v mod b*a div b < max_snat 64"
    using le assms(3) unfolding fraction_def by arith+
  show ?thesis unfolding shell_fraction_def SPECc2_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    using assms whole product sum by (simp_all add: fraction_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
qed

definition shell_key :: "nat \<Rightarrow> (int,ecost) nrest" where "shell_key n = RETURN (int n)"
lemma shell_key_hnr[sepref_fr_rules]:
  "(\<lambda>x. return x, shell_key) \<in> vid_assn\<^sup>k \<rightarrow>\<^sub>a ball_key_assn"
  unfolding shell_key_def apply sepref_to_hoare
  supply [simp] = in_br_conv sint_rel_def sint.rel_def snat_rel_def snat.rel_def snat_def snat_invar_def
  apply vcg'
  by (simp add: snat.rel_def[unfolded snat_def] word_msb_sint sep_algebra_simps)


definition shell_cursor_guard where
  "shell_cursor_guard keys q r = (\<lambda>(i,s::nat). doN {
      in_range \<leftarrow> SPECc2 ''icmp_slt'' (<) i q;
      MIf in_range (doN { key \<leftarrow> mop_array_nth keys i; SPECc2 ''icmp_sle'' (\<le>) key r })
        (RETURN False)
   })"
definition shell_cursor_step where
  "shell_cursor_step mass verts = (\<lambda>(i,s). doN {
      v \<leftarrow> mop_array_nth verts i;
      m \<leftarrow> mop_array_nth mass v;
      ASSERT (s+m<max_snat 64);
      s \<leftarrow> SPECc2 ''add'' (+) s m;
      ASSERT (i+1<max_snat 64);
      i \<leftarrow> SPECc2 ''add'' (+) i 1;
      RETURN (i,s)
   })"
definition shell_cursor where
  "shell_cursor keys verts mass q r start0 = monadic_WHILEIT (\<lambda>_. True)
    (shell_cursor_guard keys q r) (shell_cursor_step mass verts) start0"

sepref_def shell_cursor_impl is "uncurry5 shell_cursor"
  :: "(array_assn ball_key_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
      *\<^sub>a ball_key_assn\<^sup>k *\<^sub>a (vid_assn \<times>\<^sub>a vid_assn)\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
  unfolding shell_cursor_def shell_cursor_guard_def shell_cursor_step_def apply (annot_snat_const "TYPE(64)") by sepref

theorem shell_cursor_correct:
  assumes sizes: "q\<le>length keys" "q\<le>length verts" "q<max_snat 64"
    "\<And>i. i<q \<Longrightarrow> verts!i<length mass" "shell_mass mass verts q<max_snat 64"
    and bounds: "a\<le>b" "b\<le>q"
    and cut: "\<And>i. a\<le>i \<Longrightarrow> i\<le>b \<Longrightarrow> i<q \<Longrightarrow> (keys!i\<le>r)=(i<b)"
  shows "shell_cursor keys verts mass q r (a,shell_mass mass verts a) \<le>
    SPECT (emb (\<lambda>s. s=(b,shell_mass mass verts b)) (lift_acost (shell_cursor_cost (b-a))))"
proof -
  let ?M="shell_mass mass verts"
  let ?I="\<lambda>s::nat\<times>nat. a\<le>fst s \<and> fst s\<le>b \<and> snd s=?M (fst s)"
  let ?g="\<lambda>s::nat\<times>nat. fst s<b"
  let ?E="\<lambda>s::nat\<times>nat. (b-fst s) *m shell_cursor_unit"
  let ?start="(a,?M a)"
  have W: "shell_cursor keys verts mass q r ?start \<le>
    SPECT (emb (\<lambda>s. ?I s \<and> \<not>?g s) (lift_acost (?E ?start + shell_guard_exit)))"
    unfolding shell_cursor_def
  proof (rule NREST_Loops.while_rule[where B="\<lambda>_. shell_step_charge"])
    show "?I ?start" using bounds by simp
    show "wfR2 (?E s)" for s by (simp add: wfR2_costmult)
    fix s assume I: "?I s"
    obtain i m where s: "s=(i,m)" by (cases s)
    have ix: "a\<le>i" "i\<le>b" "m=?M i" using I by (simp_all add: s)
    have tail: "i<q \<Longrightarrow> i<length keys" using sizes by arith
    show "shell_cursor_guard keys q r s \<le> SPECT [?g s \<mapsto> lift_acost shell_guard_charge]"
      unfolding s shell_cursor_guard_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def SPECT_single_emb'
      apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
      using cut[OF ix(1,2)] bounds ix tail
      apply (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
      by (sc_solve; simp add: sym_cost_simps)+
    assume g: "?g s"
    have lt: "i<b" "i<q" "i<length verts" "Suc i<max_snat 64" using g s bounds sizes by auto
    have acc: "?M i + mass!(verts!i) = ?M (Suc i)" by (simp add: shell_mass_def)
    have fit: "?M (Suc i)<max_snat 64" using sizes(5) shell_mass_mono[where i="Suc i" and j=q and mass=mass and verts=verts] lt by simp
    have unit: "(b-Suc i) *m shell_cursor_unit + shell_cursor_unit \<le> (b-i) *m shell_cursor_unit"
    proof -
      have eq: "b-i=Suc (b-Suc i)" using lt by arith
      show ?thesis by (simp only: eq costmult_Suc add.commute[of shell_cursor_unit] acost_le_refl)
    qed
    show "shell_cursor_step mass verts s \<le> SPECT (emb (\<lambda>s'. ?I s' \<and> ?E s' + shell_cursor_unit \<le> ?E s)
       (lift_acost shell_step_charge))"
      unfolding s shell_cursor_step_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def
      apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
      using lt ix fit bounds unit sizes(4)[OF lt(2)]
      by (simp_all add: acc emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed
  show ?thesis unfolding shell_cursor_cost_def
    apply (rule order.trans[OF W[simplified fst_conv] SPECT_emb_mono])
    by (auto intro!: prod_eqI)
qed

context shell_points
begin

theorem shell_cursor_upto:
  assumes start: "a\<le>prefix_count r"
  shows "shell_cursor keys verts mass q r (a,shell_mass mass verts a) \<le>
    SPECT (emb (\<lambda>s. s=(prefix_count r,prefix_volume r))
      (lift_acost (shell_cursor_cost (prefix_count r-a))))"
  unfolding radius_vol apply (rule shell_cursor_correct)
         apply (rule valid_points)+
       apply assumption
      apply (rule valid_points)
     apply (rule start)
    apply (rule count_bound)
   apply (rule radius_cut; assumption)
   done
lemmas shell_cursor_upto_llvm = llvm_costed_refinement[OF shell_cursor_impl.refine[to_hnr, unfolded APP_def] shell_cursor_upto]

end

end
