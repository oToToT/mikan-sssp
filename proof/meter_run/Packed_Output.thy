section \<open>Writing mark and distance pairs or cycle triples\<close>
theory Packed_Output
  imports Output_Writes
begin

text \<open>The tag and cycle count stay in registers. For tag three
  emit a zero-extended mark and a distance for each vertex. Otherwise
  emit the k triples of the witness. On rejection k is zero.\<close>

definition out_records :: "nat \<Rightarrow> 'w::len2 ram_reply \<Rightarrow> nat" where
  "out_records n r = (if unat (fst (fst r))=3 then n else unat (fst (snd r)))"

definition out_stride :: "'w::len2 ram_reply \<Rightarrow> nat" where
  "out_stride r = (if unat (fst (fst r))=3 then 2 else 3)"

lemma records_bound:
  assumes c: "witness_contract n A s (ram_answer t n r)"
  shows "out_records n r \<le> n"
proof -
  obtain a b d k p where r: "r=((a,b,d),k,p)"
    by (cases r; rename_tac x y; case_tac x; auto)
  then show ?thesis using answer_count[OF c[unfolded r]] by (simp add: out_records_def)
qed

lemma stride_bound: "out_stride r \<le> 3"
  by (simp add: out_stride_def)

definition get_component ::
   "'w::len2 flat_store \<Rightarrow> 'w handle_words \<Rightarrow> nat \<Rightarrow> 'v::ram_fields measured" where
  "get_component t p i =
    (let (k,xs) = fetch_fields t (ram_address t p (of_nat i)) 0 (field_count TYPE('v))
     in (5+k,read_fields xs))"

lemma get_component_eq:
  "(get_component t p i::'v::ram_fields measured) =
    (5+3*field_count TYPE('v), field_load t (ram_address t p (of_nat i)))"
  by (simp add: get_component_def fetch_eq field_load_def read_row_def)

lemma component_at:
  assumes i: "i<n"
  shows "(get_component t p i::'v::ram_fields measured) =
    (5+3*field_count TYPE('v), read_slots t p n!i)"
  by (simp add: get_component_eq read_slots_def i)

definition get_record ::
    "'w::len2 flat_store \<Rightarrow> 'w ram_reply \<Rightarrow> nat \<Rightarrow> 'w word list measured" where
  "get_record t r i = (case r of ((a,b,d),k,p) \<Rightarrow>
     if unat a=3 then
       (let (j,m) = get_component t b i::1 word measured;
            (l,x) = get_component t d i::'w word measured
        in (2+j+l, write_fields (m,x)))
     else
       (let (j,e) = get_component t p i::'w word_edge measured
        in (1+j, write_fields e)))"

definition record_fields ::
   "'w::len2 reply_data \<Rightarrow> 'w ram_reply \<Rightarrow> nat \<Rightarrow> 'w word list" where
  "record_fields xs r i = (case xs of (bs,ds,zs) \<Rightarrow>
     if unat (fst (fst r))=3 then write_fields (bs!i,ds!i) else write_fields (zs!i))"

lemma record_at:
  assumes i: "i < out_records n r"
  shows "snd (get_record t r i) = record_fields (reply_arrays t n r) r i"
proof -
  obtain a b d k p where r: "r=((a,b,d),k,p)"
    by (cases r; rename_tac x y; case_tac x; auto)
  show ?thesis
  proof (cases "unat a=3")
    case True
    have j: "i<n" using i True by (simp add: out_records_def r)
    show ?thesis by (simp add: r get_record_def True component_at[OF j]
          record_fields_def reply_arrays_def)
  next
    case False
    have j: "i<unat k" using i False by (simp add: out_records_def r)
    show ?thesis by (simp add: r get_record_def False component_at[OF j]
          record_fields_def reply_arrays_def)
  qed
qed

lemma record_size:
  "length (snd (get_record t r i)) = out_stride r"
  "fst (get_record t r i) + 2*length (snd (get_record t r i)) \<le> 22"
proof -
  obtain a b d k p where r: "r=((a,b,d),k,p)"
    by (cases r; rename_tac x y; case_tac x; auto)
  show "length (snd (get_record t r i)) = out_stride r" "fst (get_record t r i) + 2*length (snd (get_record t r i)) \<le> 22"
    by (simp_all add: r get_record_def out_stride_def get_component_eq
       write_fields_def field_list_prod_def field_list_word_def
       field_count_prod_def field_count_word_def split: if_splits)
qed

text \<open>In addition to the reads, the branch, zero extension and
  stores, count a loop test, increment, multiplication by the record
  size and addition of the output base per iteration.\<close>

primrec deliver ::
   "'w::len2 ram_reply \<Rightarrow> nat \<Rightarrow> 'w flat_store \<Rightarrow> 'w flat_store measured" where
  "deliver r 0 t = (1,t)"
| "deliver r (Suc m) t =
    (let (k,u) = deliver r m t;
         (j,xs) = get_record u r m;
         (l,g) = put_span (out_stride r * m) xs (ram_cells u)
     in (k + 4 + j + l, u\<lparr>ram_cells := g\<rparr>))"

lemma deliver_step:
  assumes prev: "deliver r m t = (k,u)" and read: "get_record u r m = (j,xs)"
  shows "deliver r (Suc m) t =
     (k+4+j+2*length xs, span_store (out_stride r * m) xs u)"
  by (simp only: deliver.simps prev read Let_def prod.case split_beta fst_conv snd_conv span_cost)

lemma deliver_correct:
  fixes t :: "'w::len2 flat_store"
  assumes data: "\<And>v. same_lower t v \<Longrightarrow> reply_arrays v n r = reply_arrays t n r"
    and room: "out_stride r * out_records n r \<le> max_snat LENGTH('w)"
    and m: "m \<le> out_records n r"
  shows "fst (deliver r m t) \<le> 1 + 26 * m \<and> same_lower t (snd (deliver r m t)) \<and>
    (\<forall>i<m. get_span (snd (deliver r m t)) (out_stride r * i) (out_stride r)
             = record_fields (reply_arrays t n r) r i)"
  using m
proof (induction m)
  case 0 show ?case by simp
next
  case (Suc m)
  let ?s = "out_stride r"
  let ?base = "?s * m"
  obtain k u where prev: "deliver r m t = (k,u)" by (cases "deliver r m t")
  obtain j xs where read: "get_record u r m = (j,xs)" by (cases "get_record u r m")
  have m: "m < out_records n r" using Suc.prems by simp
  have bill: "k \<le> 1 + 26 * m" and lo: "same_lower t u"
    and old: "\<And>i. i<m \<Longrightarrow> get_span u (?s*i) ?s = record_fields (reply_arrays t n r) r i"
    using Suc.IH[OF less_imp_le[OF m]] by (simp_all add: prev)
  have len: "length xs=?s" and j: "j + 2*length xs \<le> 22"
    using record_size[of u r m] by (simp_all add: read)
  have val: "xs = record_fields (reply_arrays t n r) r m"
    using record_at[OF m, of u] by (simp only: read snd_conv data[OF lo])
  have limit: "?base + length xs \<le> max_snat LENGTH('w)"
    using order_trans[OF mult_le_mono2[OF Suc.prems, of ?s] room]
    by (simp add: len)
  let ?v = "span_store ?base xs u"
  have eq: "same_lower t ?v" by (rule same_lower_trans[OF lo span_lower[OF limit]])
  have cost: "k+4+j+2*length xs \<le> 1+26*Suc m"
  proof -
    have sum: "k+4+(j+2*length xs) \<le> (1+26 * m)+4+22"
      by (rule add_mono[OF add_mono[OF bill order_refl] j])
    show ?thesis by (subst add.assoc, rule order_trans[OF sum]) simp
  qed
  have all: "get_span ?v (?s*i) ?s = record_fields (reply_arrays t n r) r i" if i: "i<Suc m" for i
  proof (cases "i=m")
    case True
    show ?thesis unfolding True by (rule trans[OF get_span_written[OF limit, unfolded len] val])
  next
    case False
    have lt: "i<m" using False i by simp
    have earlier: "?s*i+?s \<le> ?base" using mult_le_mono2[of "Suc i" m ?s] lt by simp
    show ?thesis by (rule trans[OF get_span_earlier[OF limit earlier] old[OF lt]])
  qed
  show ?case
    by (simp only: deliver_step[OF prev read] fst_conv snd_conv cost eq simp_thms)
       (intro allI impI all, assumption)
qed

definition packed_arrays ::
    "'w::len2 flat_store \<Rightarrow> nat \<Rightarrow> 'w word \<Rightarrow> 'w word \<Rightarrow> 'w reply_data" where
  "packed_arrays u n a k =
     (if unat a=3 then
        (let labels = map (\<lambda>i. read_fields (get_span u (2*i) 2)::1 word \<times> 'w word) [0..<n]
         in (map fst labels, map snd labels, []))
      else ([], [], map (\<lambda>i. read_fields (get_span u (3*i) 3)::'w word_edge) [0..<unat k]))"

definition packed_answer where
  "packed_answer u n a k = decode_arrays a k (packed_arrays u n a k)"

lemma read_own_fields:
  assumes c: "word_codec TYPE('w::len2) ((=)::'x::{ram_fields,llvm_rep} \<Rightarrow> _)"
  shows "read_fields (write_fields x::'w word list) = (x::'x)"
proof -
  have written: "value_words x = (write_fields x::'w word list)"
    using c unfolding word_codec_def by blast
  have "x = read_fields (value_words x::'w word list)"
    using c unfolding word_codec_def Let_def by blast
  then show ?thesis by (simp only: written)
qed

lemma codec_label:
  "word_codec TYPE('w::len2) ((=)::(1 word \<times> 'w word) \<Rightarrow> _)"
  by (subst pair_equality[symmetric], rule pair_codec[OF flag_codec scalar_codec[OF order_refl]])

lemma slots_length [simp]: "length (read_slots t p k) = k" by (simp add: read_slots_def)

lemma decode_delivered:
  fixes t u :: "'w::len2 flat_store"
  assumes r_def: "r = ((a,b,d),k,p)"
    and c: "witness_contract n A s (ram_answer t n r)"
    and data: "\<And>i. i < out_records n r \<Longrightarrow>
       get_span u (out_stride r * i) (out_stride r) = record_fields (reply_arrays t n r) r i"
  shows "packed_answer u n a k = ram_answer t n r"
proof -
  have out: "packed_arrays u n a k = reply_arrays t n r"
  proof (cases "unat a=3")
    case True
    let ?bs = "read_slots t b n::1 word list"
    let ?ds = "read_slots t d n::'w word list"
    let ?labels = "map (\<lambda>i. read_fields (get_span u (2*i) 2)::1 word \<times> 'w word) [0..<n]"
    have sizes: "out_records n r=n" "out_stride r=2"
      by (simp_all add: True r_def out_records_def out_stride_def)
    have k: "unat k=0" using c
      by (simp add: r_def witness_contract_def wpub_observe_def ram_answer_def True)
    have at_i: "(read_fields (get_span u (2*i) 2)::1 word \<times> 'w word) = (?bs!i,?ds!i)" if i: "i<n" for i
    proof -
      have g: "get_span u (2*i) 2 = write_fields (?bs!i,?ds!i)"
        using data[unfolded sizes, OF i]
        by (simp add: r_def record_fields_def reply_arrays_def True)
      show ?thesis by (simp only: g read_own_fields[OF codec_label])
    qed
    have bs: "map fst ?labels = ?bs" and ds: "map snd ?labels = ?ds"
      by (rule nth_equalityI, simp, simp add: nth_map at_i)+
    have no_edges: "(read_slots t p (unat k)::'w word_edge list) = []"
      by (simp add: k read_slots_def)
    show ?thesis by (simp only: packed_arrays_def Let_def r_def reply_arrays_def prod.case
       if_P[OF True] bs ds no_edges)
  next
    case False
    let ?es = "read_slots t p (unat k)::'w word_edge list"
    let ?zs = "map (\<lambda>i. read_fields (get_span u (3*i) 3)::'w word_edge) [0..<unat k]"
    have sizes: "out_records n r=unat k" "out_stride r=3"
      by (simp_all add: False r_def out_records_def out_stride_def)
    have at_i: "?zs!i = ?es!i" if i: "i<unat k" for i
    proof -
      have g: "get_span u (3*i) 3 = write_fields (?es!i)"
        using data[unfolded sizes, OF i]
        by (simp add: r_def record_fields_def reply_arrays_def False)
      show ?thesis by (simp add: i nth_map g read_own_fields[OF codec_edge])
    qed
    have es: "?zs=?es" by (rule nth_equalityI, simp, rule at_i) simp
    show ?thesis by (simp add: packed_arrays_def r_def reply_arrays_def False es)
  qed
  show ?thesis unfolding packed_answer_def out by (simp only: r_def ram_answer_arrays)
qed

text \<open>Select the count and stride once, then return the tag and
  cycle length in two registers.\<close>

definition copy_result :: "'w::len2 word \<Rightarrow> 'w ram_reply \<Rightarrow> ('w,'w word \<times> 'w word) ram_prog" where
  "copy_result N r = M.M (\<lambda>t.
     let (k,u) = deliver r (out_records (unat N) r) t
     in SUCC (fst (fst r),fst (snd r)) (4+k) u)"

lemma copy_result_post:
  fixes t :: "'w::len2 flat_store"
  assumes c: "witness_contract n A s (ram_answer t n r)"
    and data: "\<And>v. same_lower t v \<Longrightarrow> reply_arrays v n r = reply_arrays t n r"
    and space: "3*n < max_snat LENGTH('w)"
  obtains a k C u where "run (copy_result (of_nat n) r) t = SUCC (a,k) C u"
    "packed_answer u n a k = ram_answer t n r"
    "same_lower t u" "C \<le> 5 + 26*n"
    "unat k \<le> n" "3 * unat k < max_snat LENGTH('w)"
proof -
  let ?m = "out_records n r"
  have sz: "?m \<le> n" by (rule records_bound[OF c])
  have limit: "out_stride r * ?m \<le> max_snat LENGTH('w)"
    by (rule order_trans[OF mult_le_mono[OF stride_bound sz] less_imp_le[OF space]])
  have small: "n < max_snat LENGTH('w)"
    by (rule le_less_trans[OF _ space]) simp
  obtain a b d k p where r: "r=((a,b,d),k,p)"
    by (cases r; rename_tac x y; case_tac x; auto)
  obtain j u where ex: "deliver r ?m t = (j,u)" by (cases "deliver r ?m t")
  have run: "run (copy_result (of_nat n) r) t = SUCC (a,k) (4+j) u"
    by (simp add: copy_result_def small_word[OF small] ex[unfolded r] r)
  have correct: "j \<le> 1 + 26 * ?m \<and> same_lower t u \<and>
      (\<forall>i<?m. get_span u (out_stride r * i) (out_stride r) = record_fields (reply_arrays t n r) r i)"
    by (rule deliver_correct[of t n r ?m, OF _ limit order_refl, unfolded ex fst_conv snd_conv],
        rule data, assumption)
  have answer: "packed_answer u n a k = ram_answer t n r"
    by (rule decode_delivered[OF r c]) (use correct in blast)
  have cost: "4+j \<le> 5 + 26*n"
  proof -
    have "4+j \<le> 4+(1+26 * ?m)" by (rule add_left_mono[OF conjunct1[OF correct]])
    also have "\<dots> \<le> 4+(1+26*n)" by (intro add_left_mono mult_le_mono2 sz)
    finally show ?thesis by simp
  qed
  have k: "unat k\<le>n" by (rule answer_count[OF c[unfolded r]])
  show thesis by (rule that[OF run answer conjunct1[OF conjunct2[OF correct]] cost k
      le_less_trans[OF mult_le_mono2[OF k] space]])
qed

end
