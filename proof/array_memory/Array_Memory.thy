section \<open>A concrete initial array and recovery of its stored credits\<close>
theory Array_Memory
  imports "Mikan_Word_Ops.NREST_Loops"
begin

text \<open>Put the input in block zero. A zero-length input uses the null
  pointer and does not allocate a block.\<close>

definition array_base :: "'a::llvm_rep list \<Rightarrow> 'a ptr" where
  "array_base xs = (if xs = [] then null else PTR (LLVM_PTR (RP_ADDR (ADDR 0 this_addr))))"

definition array_memory :: "'a::llvm_rep list \<Rightarrow> llvm_memory" where
  "array_memory xs = (if xs = [] then llvm_empty_memory
     else LLVM_MEMORY (MEMORY [Some (map (llvm_val.the_val \<circ> to_val) xs)]))"

definition array_deposit :: "'a list \<Rightarrow> cost" where
  "array_deposit xs = cost ''if'' 1 + cost ''ptrcmp_eq'' 1 +
     (if xs=[] then 0 else cost ''free'' 1)"

lemma array_cells:
  fixes xs :: "base_llvm_val list"
  shows "(\<Union>*i\<in>{0..<int (length xs)}.
           ab.ba.pto (xs ! nat i) (RP_ADDR (ADDR k (this_addr +\<^sub>a i)))) =
         EXACT (0(k := (list\<alpha> val_\<alpha> xs,0)))"
proof -
  have cells: "(\<Union>*i\<in>{0..<int (length xs)}.
           ab.ba.pto (xs ! nat i) (RP_ADDR (ADDR k (this_addr +\<^sub>a i)))) =
        (\<Union>*i\<in>{0..<int (length xs)}.
           EXACT (0(k := (0(nat i:=val_\<alpha> (xs ! nat i)),0))))"
    by (rule sep_set_img_cong) (auto simp: ab.lift_pto_exact)
  show ?thesis unfolding cells
  proof (induction xs rule: rev_induct)
    case Nil then show ?case by (auto simp: sep_algebra_simps del: ext intro!: ext)
  next
    case (snoc x xs)
    have eq: "(\<Union>*i\<in>{0..<int (length xs)}. EXACT (0(k := (0(nat i:=val_\<alpha> ((xs@[x]) ! nat i)),0)))) =
                  EXACT (0(k := (list\<alpha> val_\<alpha> xs,0::int tsa_opt)))"
      by (subst snoc.IH[symmetric], rule sep_set_img_cong) (auto simp: nth_append nat_less_iff)
    have len: "int (length (xs@[x])) = int (length xs)+1" by simp
    show ?case
      apply (simp only: len)
      apply (subst ab.atLeast_lessThan_plus1(2))
      apply simp
      apply (subst sep_set_img_insert, simp)
      apply (subst eq)
      by (auto simp: list\<alpha>_snoc sep_algebra_simps sep_disj_fun_def sep_conj_def list\<alpha>_at_len
          cong del: if_cong del: ext intro!: ext)
  qed
qed

abbreviation initial_values :: "'a::llvm_rep list \<Rightarrow> base_llvm_val list" where
  "initial_values xs \<equiv> map (llvm_val.the_val \<circ> to_val) xs"

abbreviation block_root :: "nat \<Rightarrow> llvm_ptr" where
  "block_root k \<equiv> LLVM_PTR (RP_ADDR (ADDR k this_addr))"

lemma initial_cells:
  fixes xs :: "'a::llvm_rep list"
  shows "(\<Union>*i\<in>{0..<int (length xs)}. llvm_pto (to_val (xs ! nat i)) (block_root k +\<^sub>a i)) =
        EXACT (0(k := (list\<alpha> val_\<alpha> (initial_values xs),0))) \<circ> llvm_amemory.the_amemory"
  unfolding llvm_pto_def aidx_llvm_ptr_def
  apply (subst xfer_sep_set_img1)
  apply (subst array_cells[symmetric])
  apply (rule arg_cong[where f="\<lambda>p. p \<circ> llvm_amemory.the_amemory"])
  apply (rule sep_set_img_cong)
  by (auto simp: nth_map nat_less_iff)

lemma initial_block:
  fixes xs :: "'a::llvm_rep list"
  assumes ne: "xs \<noteq> []"
  shows "((\<Union>*i\<in>{0..<int (length xs)}. llvm_pto (to_val (xs ! nat i)) (block_root 0 +\<^sub>a i)) **
         llvm_malloc_tag (int (length xs)) (block_root 0)) (llvm_\<alpha> (array_memory xs))"
proof -
  have tag: "int (length xs) \<in> range (ab.tag_of :: base_llvm_val list \<Rightarrow> int)"
    by (rule range_eqI[where x="initial_values xs"]) (simp add: ab.tag_of_def)
  show ?thesis
    apply (subst initial_cells)
    unfolding llvm_malloc_tag_def llvm_\<alpha>_def
    apply (subst xfer_sep_conj)
    apply (simp add: array_memory_def ne ab.ba.tag_def ab.ba.\<alpha>_def ab.ba.\<alpha>tag_def
        sep_algebra_simps pred_lift_extract_simps zero_tsa_opt_def[symmetric] tag)
    by (auto simp: ab.tag_of_def ab.\<alpha>_def list\<alpha>_def option\<alpha>_alt sep_algebra_simps
       sep_conj_def sep_disj_fun_def del: ext intro!: ext)
qed

context llvm_prim_mem_setup
begin

lemma held_credit:
  "($c ** FST P) (x,c)"
  if "P x"
  using that by (auto simp: time_credits_assn_def SND_project_frame sep_conj_def sep_algebra_simps)

lemma nonempty_array:
  fixes xs :: "'a::llvm_rep list"
  assumes ne: "xs \<noteq> []"
  shows "\<upharpoonleft>LLVM_DS_Array.array_assn xs (array_base xs)
          (llvm_\<alpha> (array_memory xs), lift_acost (cost ''free'' 1))"
  unfolding LLVM_DS_Array.array_assn_def ll_range_def ll_pto_def ll_malloc_tag_def
  apply (simp add: array_base_def ne abase_ptr_def abase_llvm_ptr_def aidx_ptr_def
    this_addr_baddr_def abase_baddr_def)
  apply (subst FST_distrib_img[symmetric])
  apply (simp add: sep_algebra_simps del: FST_distrib_img)
  apply (subst sep_conj_left_commute)
  apply (subst FST_conj_conv)
  apply (rule held_credit)
  using initial_block[OF ne] by (simp only: this_addr_baddr_def this_addr_list_def)

lemma empty_concrete_memory [simp]: "llvm_\<alpha> llvm_empty_memory = 0"
  unfolding llvm_empty_memory_def ab.ba.empty_memory_def llvm_\<alpha>_def ab.ba.\<alpha>_def
  by (simp add: zero_llvm_amemory_def)

lemma credit_state:
  assumes "P (h,d)"
  shows "($c ** P) (h,c+d)"
  unfolding time_credits_assn_def SND_project_frame
  unfolding sep_conj_def
  apply (rule exI[where x=c], rule exI[where x=d])
  using assms by (auto simp: sep_disj_acost_def sep_disj_enat_def)

theorem raw_array_ready:
  fixes xs :: "'a::llvm_rep list"
  shows "raw_array_assn xs (array_base xs)
           (llvm_\<alpha> (array_memory xs), lift_acost (array_deposit xs))"
  unfolding LLVM_DS_NArray.narray_assn_def
  apply (cases xs)
  subgoal by (simp add: array_memory_def array_base_def array_deposit_def
         sep_algebra_simps time_credits_add dollar_aux_conv lift_acost_propagate)
  subgoal for x ys
    using nonempty_array[of "x#ys"]
    apply (simp add: array_deposit_def lift_acost_propagate time_credits_add)
    apply (subst sep_conj_commute)
    by (rule credit_state)
  done

definition array_region :: "'a::llvm_rep list \<Rightarrow> 'a ptr \<Rightarrow> llvm_assn" where
  "array_region xs p =
     (if xs = [] then \<up>(p = null) else
       \<up>(abase p) **
       (\<Union>*i\<in>{0..<int (length xs)}. llvm_pto (to_val (xs ! nat i)) (the_raw_ptr p +\<^sub>a i)) **
       llvm_malloc_tag (int (length xs)) (the_raw_ptr p))"

lemma raw_array_shape:
  "raw_array_assn xs p = ($lift_acost (array_deposit xs) ** FST (array_region xs p))"
  unfolding LLVM_DS_NArray.narray_assn_def LLVM_DS_Array.array_assn_def ll_range_def
    ll_pto_def ll_malloc_tag_def array_region_def array_deposit_def
  by (cases xs)
    (simp_all add: aidx_ptr_def sep_algebra_simps FST_conj_conv[symmetric]
          lift_acost_propagate time_credits_add[symmetric] sep_conj_c)

lemma raw_array_credit:
  assumes "raw_array_assn xs p s"
  shows "snd s = lift_acost (array_deposit xs)"
  using assms unfolding raw_array_shape
  by (cases s) (auto simp: sep_conj_def dollar_aux_conv sep_algebra_simps)

lemma deposit_length:
  assumes "length xs = length ys"
  shows "array_deposit xs = array_deposit ys"
  using assms unfolding array_deposit_def by (cases xs; cases ys; simp)

lemma represented_array:
  assumes a: "is_pure A"
  shows "array_assn A xs p s \<longleftrightarrow>
    (\<exists>ys. (ys,xs)\<in>\<langle>the_pure A\<rangle>list_rel \<and> raw_array_assn ys p s)"
  unfolding pure_array_assn_alt[OF a] hr_comp_def
  by (auto simp: sep_algebra_simps pred_lift_extract_simps)

lemma array_prepared:
  assumes a: "is_pure A" and ys: "(ys,xs)\<in>\<langle>the_pure A\<rangle>list_rel"
  shows "array_assn A xs (array_base ys)
           (llvm_\<alpha> (array_memory ys), lift_acost (array_deposit xs))"
  using raw_array_ready[of ys] ys
    deposit_length[OF list_rel_imp_same_length[OF ys]]
  by (auto simp: represented_array[OF a])

lemma represented_credit:
  assumes p: "is_pure A" and "array_assn A xs p s"
  shows "snd s = lift_acost (array_deposit xs)"
proof -
  obtain ys where rel: "(ys,xs)\<in>\<langle>the_pure A\<rangle>list_rel" and a: "raw_array_assn ys p s"
    using assms by (auto simp: represented_array[OF p])
  show ?thesis using raw_array_credit[OF a] deposit_length[OF list_rel_imp_same_length[OF rel]] by simp
qed

end

text \<open>The address check and the deallocation of an input array come
  with their own credits. An input preserved by the triple
  returns those credits intact. Only the remaining budget can be spent.\<close>

lemma retained_credit_bound:
  fixes C T D :: cost
  assumes paid: "le_cost_ecost C (lift_acost T + lift_acost D)"
    and left: "minus_ecost_cost (lift_acost T + lift_acost D) C = lift_acost D + R"
  shows "C \<le> T"
proof -
  have bound: "the_acost C i \<le> the_acost T i" for i
  proof -
    have c: "the_acost C i \<le> the_acost T i + the_acost D i"
      using paid unfolding le_cost_ecost_def
      by (auto simp: lift_acost_def plus_acost_alt)
    have r: "enat (the_acost T i + the_acost D i - the_acost C i)
              = enat (the_acost D i) + the_acost R i"
      using arg_cong[OF left, where f="\<lambda>r. the_acost r i"]
      by (cases R) (simp add: minus_ecost_cost_def lift_acost_def plus_acost_alt)
    have "enat (the_acost D i) \<le> enat (the_acost T i + the_acost D i - the_acost C i)"
      by (subst r) simp
    then show ?thesis using c by simp
  qed
  show ?thesis using bound by (cases C; cases T) (simp add: less_eq_acost_def)
qed

lemma spent_sum_le:
  assumes le: "(C::cost) \<le> T" and wf: "wfR2 T"
  shows "wfR2 C" "Sum_any (the_acost C) \<le> Sum_any (the_acost T)"
proof -
  let ?I = "{i. the_acost T i \<noteq> 0}"
  have b: "the_acost C i \<le> the_acost T i" for i
    using le by (cases C; cases T) (auto simp: less_eq_acost_def)
  have fin: "finite ?I" using wf by (simp add: wfR2_def)
  have sub: "{i. the_acost C i \<noteq> 0} \<subseteq> ?I"
    by (auto intro: less_le_trans[OF _ b])
  show "wfR2 C" unfolding wfR2_def by (rule finite_subset[OF sub fin])
  show "Sum_any (the_acost C) \<le> Sum_any (the_acost T)"
    apply (subst Sum_any.expand_superset[OF fin sub])
    unfolding Sum_any.expand_set by (intro sum_mono b)
qed

definition memory_holds :: "ll_assn \<Rightarrow> llvm_memory \<Rightarrow> bool" where
  "memory_holds P h \<longleftrightarrow> (\<exists>c. P (llvm_\<alpha> h,c))"

lemma preserved_run:
  fixes f :: "'r llM"
  assumes triple: "llvm_htriple ($lift_acost T ** P) f (\<lambda>r. (EXS x. \<up>(W x) ** R x r) ** P)"
    and pre: "P (llvm_\<alpha> s,lift_acost D)"
    and refund: "\<And>z. P z \<Longrightarrow> snd z = lift_acost D"
  obtains r x c s' where "run f s = SUCC r c s'" "c \<le> T" "W x"
    "memory_holds (R x r ** P ** GC) s'"
proof -
  let ?cr = "lift_acost T + lift_acost D"
  have start: "(($lift_acost T ** P) ** \<box>) (ll_\<alpha> (s, ?cr))"
    unfolding sep_conj_empty ll_\<alpha>_def lift_\<alpha>_cost_def prod.case
    by (rule llvm_prim_mem_setup.credit_state, rule pre)
  from triple[unfolded htriple_def, rule_format, OF start, unfolded wp_alt]
  obtain r c s' where run: "run f s = SUCC r c s'" and paid: "le_cost_ecost c ?cr" and post:
    "((((EXS x. \<up>(W x) ** R x r) ** P) ** GC) ** \<box>)
       (ll_\<alpha> (s',minus_ecost_cost ?cr c))" by blast
  let ?h = "(llvm_\<alpha> s', minus_ecost_cost ?cr c)"
  obtain x where answer: "W x" and resp: "(R x r ** P ** GC) ?h"
    using post by (auto simp: sep_conj_exists sep_conj_assoc sep_conj_empty
         pred_lift_extract_simps ll_\<alpha>_def lift_\<alpha>_cost_def)
  have "(P ** (R x r ** GC)) ?h" using resp by (simp add: sep_conj_ac)
  then obtain u v where p: "P u" and h: "?h=u+v" by (auto elim: sep_conjE)
  have credit: "minus_ecost_cost ?cr c = lift_acost D + snd v"
    using arg_cong[OF h, where f=snd] refund[OF p] by simp
  show thesis using that[OF run retained_credit_bound[OF paid credit] answer]
    resp by (auto simp: memory_holds_def)
qed

end
