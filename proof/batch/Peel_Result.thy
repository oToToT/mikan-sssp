section \<open>Interpreting the two peels on the original graph\<close>
theory Peel_Result
  imports Peel_View_W
begin

context band_ram
begin

abbreviation "cut_width mid \<equiv> D*(if mid then Gr.Gi else Gr.Go) div (4*Gr.Go*Gr.J2)"

definition trace_on where
  "trace_on U ps \<longleftrightarrow> distinct (map snd ps) \<and> sorted (map fst ps) \<and> set (map snd ps) \<subseteq> U"

abbreviation "heavy_on U S out ps \<equiv> trace_on U ps \<and> thin_trace U S out ps"

abbreviation "wide_sides U z h \<equiv>
  Side_Light (U - after_wide_cut U (Some z)) (batch_pad U z) (batch_band U h z)"

definition visit_view_ok :: "nat set \<Rightarrow> nat set \<Rightarrow> nat wide_cut option \<Rightarrow> wseed_view \<Rightarrow> bool" where
  "visit_view_ok U S ans view \<longleftrightarrow> (case view of (lit,out,ps,qs,v,u) \<Rightarrow>
    if lit then trace_on U (map hrec ps) \<and> qs = [] \<and>
      (\<exists>z. ans = Some z \<and> fst (snd (snd z)) = out \<and>
        length ps \<le> 16 * G.vol (U - after_wide_cut U (Some z)) \<and>
        rabs (map hrec ps) (zab v) = wide_sides U z (cut_width False) \<and>
        rabs (map hrec ps) (zab u) = wide_sides U z (cut_width True))
    else ans = None \<and> heavy_on U S True (map hrec ps) \<and> heavy_on U S False (map hrec qs))"

definition visit_debit where
  "visit_debit U ans = (case ans of None \<Rightarrow> G.vol U
    | Some z \<Rightarrow> 2 * G.vol (U - after_wide_cut U (Some z)))"

definition usable_rows where
  "usable_rows rows \<longleftrightarrow> (\<exists>a h. rows = installed_rows a h \<and> length a = N \<and> h \<le> N \<and> (\<forall>v\<in>set a. v<N))"

abbreviation "seed_rate \<equiv> 351000::nat"
abbreviation "eid_ext out \<equiv> eid out @ replicate N (length cst)"
abbreviation "seed_params_at M \<equiv> (D,M,Gr.L,Gr.Go,Gr.J2,4*Gr.Go*Gr.J2)"
abbreviation "ready_wide m t ws \<equiv> vworkspace_ok (Suc (Suc N)) (vq_sentinel N) (bits N) (vq_capacity N m) t ws"

end

context grid_word_ram
begin

lemma cut_width_eq: "cut_width mid = grid_w Gr.en mid"
proof (cases mid)
  case False
  have "4*Gr.Go*Gr.J2 = (4*Gr.J2)*Gr.Go" by (simp only: mult_ac)
  then show ?thesis by (simp only: False if_False L_band; simp add: mult_ac)
next
  case True
  have eq: "4*Gr.Go*Gr.J2 = (4*(Gr.G0*Gr.J2))*Gr.Gi" by (simp only: Gr.nested_widths(3) mult_ac)
  show ?thesis by (simp only: True if_True eq L_band; simp)
qed

end

context vseed_rows
begin

lemma visible_trace:
  assumes rec: "recovered m stamp s"
  shows "trace_on U (visible s out)"
proof -
  obtain h where tr: "S.cert out h (map hrec (snd (vkept s out)))" using rec unfolding recovered_def by blast
  show ?thesis using tr unfolding seed_trace_def trace_on_def by blast
qed

lemma visit_result:
  assumes rec: "recovered m stamp s" and view: "view_ok s x" and C: "vseed_const B m"
  shows "visit_view_ok U seed_ids full x"
proof -
  obtain lit out ps qs v u where x: "x=(lit,out,ps,qs,v,u)" by (cases x)
  note p = view[unfolded x view_ok_def prod.case]
  show ?thesis
  proof (cases lit rule: bool.exhaust)
    case True
    obtain z where chosen: "win = Some out" and pv: "map hrec ps = visible s out" "qs = []"
      and f: "full = Some z" and side: "rabs (map hrec ps) (zab v) = sides z peel_width"
      "rabs (map hrec ps) (zab u) = sides z inner_width"
      using p[unfolded True if_True] by blast
    obtain l i where ch: "S.choice out = Light_Cut l i" using light_record(2)[OF rec chosen]
      by (cases "S.choice out") auto
    have dir: "fst (snd (snd z)) = out" unfolding light_cut[OF chosen ch f] S.A.as_cut_def by simp
    have trace: "trace_on U (map hrec ps)" unfolding pv(1) by (rule visible_trace[OF rec])
    have len: "length ps \<le> 16*G.vol (U - after_wide_cut U (Some z))"
    proof -
      have "length ps = length (visible s out)" by (simp only: pv[symmetric] length_map)
      also have "\<dots> \<le> 8*payment" by (rule order_trans[OF live_records_bounds(1) retained_cost(4)[OF rec C]])
      also have "\<dots> \<le> 16*G.vol (U - after_wide_cut U (Some z))" using search_payment[OF f] by arith
      finally show ?thesis .
    qed
    show ?thesis unfolding x visit_view_ok_def prod.case True if_True if_False
      by (intro conjI trace pv(2) exI[of _ z] f dir len side)
  next
    case False
    have a: "win = None" and f: "full = None" and pv: "map hrec ps = visible s True" "map hrec qs = visible s False"
      using p[unfolded False if_False] by (simp only: if_False; blast)+
    show ?thesis unfolding x visit_view_ok_def prod.case False if_False pv
      by (intro conjI f visible_trace[OF rec] heavy_thin_trace[OF rec a] visible_trace[where out=False, OF rec, unfolded if_False] heavy_thin_trace[where out=False, OF rec a, unfolded if_False])
  qed
qed

lemma payment_bound: "payment \<le> visit_debit U full"
proof (cases full)
  case None then have "win=None" using selected_side by (cases win) auto
  then show ?thesis by (simp add: visit_debit_def None)
next
  case (Some z) show ?thesis unfolding visit_debit_def Some option.case by (rule search_payment[OF Some])
qed

lemma seed_total_time:
  "vseeds_cost + (view_cost + (1+0) + 1 + 1 + 0) \<le> seed_rate * visit_debit U full + 56"
  using payment_bound by (simp only: distrib_left distrib_right mult.assoc; linarith)

end
end
