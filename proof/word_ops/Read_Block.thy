section \<open>Reading a represented array back from concrete LLVM memory\<close>
theory Read_Block
  imports Array_Memory
begin

abbreviation heap_blocks :: "llvm_memory \<Rightarrow> base_llvm_block option list" where
  "heap_blocks h \<equiv> memory.the_memory (llvm_memory.the_memory h)"

text \<open>The root address and exact block contents, including the
  absence of an allocation for an empty array.\<close>

definition stored_block :: "llvm_memory \<Rightarrow> 'a::llvm_rep ptr \<Rightarrow> 'a list \<Rightarrow> bool" where
  "stored_block h p ys \<longleftrightarrow>
     (if ys=[] then p=null
      else \<exists>k. p=PTR (block_root k) \<and> k < length (heap_blocks h) \<and>
        heap_blocks h ! k = Some (initial_values ys))"

definition read_block :: "llvm_memory \<Rightarrow> 'a::llvm_rep ptr \<Rightarrow> 'a list" where
  "read_block h p =
    (case llvm_ptr.the_ptr (the_raw_ptr p) of
       RP_NULL \<Rightarrow> []
     | RP_ADDR (ADDR k _) \<Rightarrow> map (from_val \<circ> LLVM_VAL) (the (heap_blocks h ! k)))"

lemma read_stored:
  assumes "stored_block h p ys"
  shows "read_block h p = ys"
  using assms unfolding stored_block_def read_block_def
  by (auto simp: null_def llvm_null_def map_map o_def split: if_splits)

lemma array_tag_root:
  assumes "llvm_malloc_tag t (the_raw_ptr p) y"
  obtains k where "p=PTR (block_root k)"
proof -
  obtain q where p: "p=PTR (LLVM_PTR q)" by (cases p; metis llvm_ptr.exhaust)
  show thesis using assms that unfolding p llvm_malloc_tag_def ab.ba.tag_def
    by (cases q) (auto simp: sep_algebra_simps pred_lift_extract_simps split: addr.splits)
qed

lemma val_cells_inj:
  assumes "list\<alpha> val_\<alpha> xs = list\<alpha> val_\<alpha> ys" "int (length xs) = int (length ys)"
  shows "xs = ys"
proof (rule nth_equalityI)
  show l: "length xs = length ys" using assms by simp
  fix i assume i: "i < length xs"
  show "xs!i=ys!i" using fun_cong[OF assms(1), of i] i l by (simp add: list\<alpha>_def)
qed

lemma whole_block:
  fixes xs :: "base_llvm_val list"
  assumes disj: "f ## 0(k := (list\<alpha> val_\<alpha> xs,TRIV (int (length xs))))"
    and eq: "ab.ba.\<alpha> (llvm_memory.the_memory h) =
       f + 0(k := (list\<alpha> val_\<alpha> xs,TRIV (int (length xs))))"
  shows "k < length (heap_blocks h) \<and> heap_blocks h ! k = Some xs"
proof -
  have d: "f k ## (ab.\<alpha> xs, TRIV (int (length xs)))"
    using disj[unfolded sep_disj_fun_def, rule_format, of k] by (simp add: ab.\<alpha>_def)
  have e: "list\<alpha> (option\<alpha> (\<lambda>x. (ab.\<alpha> x,ab.ba.\<alpha>tag x))) (heap_blocks h) =
         f + 0(k := (ab.\<alpha> xs, TRIV (int (length xs))))"
    using eq[unfolded ab.ba.\<alpha>_def] by (cases "llvm_memory.the_memory h") (simp add: ab.\<alpha>_def)
  show ?thesis
  proof (rule ab.ba.complete_splitE[OF ab.blk_complete_tag d e])
    fix ys
    assume k: "k < length (heap_blocks h)" and at: "heap_blocks h ! k = Some ys" and
      a: "ab.\<alpha> xs = ab.\<alpha> ys" and t: "int (length xs) = ab.tag_of ys"
    have "xs=ys" using a t by (auto simp: ab.\<alpha>_def ab.tag_of_def intro: val_cells_inj)
    then show ?thesis using k at by simp
  qed
qed

context llvm_prim_mem_setup
begin

lemma region_root:
  assumes r: "array_region xs p z" and ne: "xs\<noteq>[]"
  obtains k where "p=PTR (block_root k)" "llvm_amemory.the_amemory z =
      0(k := (list\<alpha> val_\<alpha> (initial_values xs),TRIV (int (length (initial_values xs)))))"
proof -
  obtain t where "llvm_malloc_tag (int (length xs)) (the_raw_ptr p) t"
    using r ne unfolding array_region_def by (auto simp: pred_lift_extract_simps elim: sep_conjE)
  then obtain k where k: "p=PTR (block_root k)" by (rule array_tag_root)
  show thesis
    apply (rule that[OF k])
    using r
    apply (simp only: array_region_def if_not_P[OF ne] k ptr.sel initial_cells
       llvm_malloc_tag_def xfer_sep_conj)
    by (auto simp: pred_lift_extract_simps ab.ba.tag_def sep_algebra_simps
        sep_conj_def sep_disj_fun_def del: ext intro!: ext)
qed

lemma region_stored:
  assumes r: "array_region ys p z" and d: "z ## f" and h: "llvm_\<alpha> h = z + f"
  shows "stored_block h p ys"
proof (cases "ys=[]")
  case True then show ?thesis using r
    by (simp add: stored_block_def array_region_def pred_lift_extract_simps sep_algebra_simps)
next
  case False
  obtain k where k: "p=PTR (block_root k)" and z: "llvm_amemory.the_amemory z =
      0(k := (list\<alpha> val_\<alpha> (initial_values ys),TRIV (int (length (initial_values ys)))))"
    by (rule region_root[OF r False])
  have d': "llvm_amemory.the_amemory f ## llvm_amemory.the_amemory z"
    using d by (auto simp: sep_disj_llvm_amemory_def sep_algebra_simps)
  have h': "ab.ba.\<alpha> (llvm_memory.the_memory h) =
        llvm_amemory.the_amemory f + llvm_amemory.the_amemory z"
    using h d' by (simp add: llvm_\<alpha>_def plus_llvm_amemory_def sep_algebra_simps)
  show ?thesis using False k whole_block[OF d'[unfolded z] h'[unfolded z]]
      by (auto simp: stored_block_def)
qed

end

text \<open>Project a single part of a separating conjunction. The frame
  may contain other arrays and arbitrary remaining credits.\<close>

definition held_in :: "ll_assn \<Rightarrow> llvm_memory \<Rightarrow> bool" where
  "held_in P h \<longleftrightarrow> (\<exists>F. memory_holds (P ** F) h)"

lemma held_conj:
  assumes held: "held_in (P ** Q) h"
  shows "held_in P h" "held_in Q h"
proof -
  obtain F where a: "memory_holds ((P ** Q) ** F) h"
    using held unfolding held_in_def by blast
  show "held_in P h" unfolding held_in_def
    by (rule exI[where x="Q ** F"]) (use a in \<open>simp add: sep_conj_ac\<close>)
  show "held_in Q h" unfolding held_in_def
    by (rule exI[where x="P ** F"]) (use a in \<open>simp add: sep_conj_ac\<close>)
qed

lemma held_pair:
  assumes "held_in ((A \<times>\<^sub>a B) (x,y) (p,q)) h"
  shows "held_in (A x p) h" "held_in (B y q) h"
  by (rule held_conj[OF assms[unfolded prod_assn_def prod.case]])+

lemma held_pure:
  assumes "held_in (pure A x p) h"
  shows "(p,x)\<in>A"
  using assms by (auto simp: held_in_def memory_holds_def pure_def pred_lift_extract_simps)

context llvm_prim_mem_setup
begin

lemma held_array:
  assumes a: "is_pure A" and held: "held_in (array_assn A xs p) h"
  obtains ys where "(ys,xs) \<in> \<langle>the_pure A\<rangle>list_rel" "stored_block h p ys"
proof -
  obtain u v c where p: "array_assn A xs p u" and dis: "u ## v" and
    sum: "(llvm_\<alpha> h,c) = u + v"
    using held unfolding held_in_def memory_holds_def by (auto elim: sep_conjE)
  have d: "fst u ## fst v" using dis by (simp add: sep_disj_prod_def)
  have h: "llvm_\<alpha> h = fst u + fst v"
    using arg_cong[OF sum, where f=fst] by simp
  obtain ys where ys: "(ys,xs)\<in>\<langle>the_pure A\<rangle>list_rel" and r: "raw_array_assn ys p u"
    using p unfolding represented_array[OF a] by blast
  have reg: "array_region ys p (fst u)" using r unfolding raw_array_shape
    by (cases u) (auto simp: sep_conj_def dollar_aux_conv sep_algebra_simps)
  show thesis by (rule that[OF ys region_stored[OF reg d h]])
qed

lemma held_read:
  assumes a: "is_pure A" and held: "held_in (array_assn A xs p) h"
  shows "stored_block h p (read_block h p)" "(read_block h p,xs) \<in> \<langle>the_pure A\<rangle>list_rel"
proof -
  obtain ys where r: "(ys,xs) \<in> \<langle>the_pure A\<rangle>list_rel" and b: "stored_block h p ys"
    by (rule held_array[OF a held])
  show "stored_block h p (read_block h p)" "(read_block h p,xs) \<in> \<langle>the_pure A\<rangle>list_rel"
    using r b unfolding read_stored[OF b] by simp_all
qed

lemma read_decoded:
  assumes a: "is_pure A" and held: "held_in (array_assn A xs p) h"
    and decode: "\<And>y x. (y,x)\<in>the_pure A \<Longrightarrow> f y=x"
  shows "map f (read_block h p) = xs"
  using held_read(2)[OF a held] by (induction rule: list_rel_induct) (simp_all add: decode)

lemma read_encoded:
  assumes a: "is_pure A" and held: "held_in (array_assn A xs p) h"
    and encode: "\<And>y x. (y,x)\<in>the_pure A \<Longrightarrow> y=f x"
  shows "read_block h p = map f xs"
  using held_read(2)[OF a held] by (induction rule: list_rel_induct) (simp_all add: encode)

end

end
