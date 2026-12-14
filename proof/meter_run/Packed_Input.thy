section \<open>Expanding consecutive input words in place\<close>
theory Packed_Input
  imports "Mikan_Meter_Program.Metered_Code" "Mikan_Word_RAM.Word_Interface"
begin

text \<open>The caller stores the tail, head and weight of edge i at
  addresses 3i, 3i+1 and 3i+2. The copy runs backwards so that its
  source and destination may occupy the same memory. The block header
  is written last, as it can overwrite one of the input triples.\<close>

definition consecutive :: "('w::len word \<Rightarrow> 'w word) \<Rightarrow> 'w word \<Rightarrow> 'w word list" where
  "consecutive f i = (let p = 3*i in [f p, f (p+1), f (p+2)])"

definition packed_input :: "arc list \<Rightarrow> ('w::len2 word \<Rightarrow> 'w word) \<Rightarrow> bool" where
  "packed_input A f \<longleftrightarrow> (\<forall>i<length A. consecutive f (of_nat i) =
    write_fields ((word_edges A::'w word_edge list)!i))"

lemma consecutive_nat:
  "consecutive f (of_nat i) =
    [f (of_nat (3*i)), f (of_nat (3*i+1)), f (of_nat (3*i+2))]"
  by (simp add: consecutive_def Let_def of_nat_mult of_nat_add add.commute)

lemma packed_index:
  assumes fit: "rows_fit TYPE('w::len2) m" and i: "i<m" and j: "j<3"
  shows "unat (of_nat (3*i+j)::'w word) = 3*i+j"
proof -
  have small: "3*i+j < row_stride * Suc m"
  proof -
    have le: "3 \<le> row_stride" by (simp add: row_stride_def bank_count_def)
    have lt: "3*i+j < 3*Suc i" using j by simp
    have sz: "Suc i \<le> Suc m" using i by simp
    have up: "3*Suc i \<le> row_stride * Suc m" by (rule mult_le_mono[OF le sz])
    show ?thesis by (rule less_le_trans[OF lt up])
  qed
  show ?thesis by (rule small_word[OF less_trans[OF small fit[unfolded rows_fit_def]]])
qed

text \<open>A mathematical encoding witnesses that the initial memory
  condition is satisfiable for every admissible array. All other
  cells can have arbitrary contents.\<close>

definition consecutive_input :: "arc list \<Rightarrow> ('w::len2 word \<Rightarrow> 'w word) \<Rightarrow> 'w word \<Rightarrow> 'w word" where
  "consecutive_input A f p = (if unat p < 3*length A then
    (write_fields ((word_edges A::'w word_edge list)!(unat p div 3))) ! (unat p mod 3)
    else f p)"

lemma packed_input_exists:
  fixes f :: "'w::len2 word \<Rightarrow> 'w word"
  assumes fit: "rows_fit TYPE('w) (length A)"
  shows "packed_input A (consecutive_input A f)"
proof (unfold packed_input_def, intro allI impI)
  fix i assume i: "i<length A"
  let ?x = "write_fields ((word_edges A::'w word_edge list)!i)::'w word list"
  have nth: "consecutive_input A f (of_nat (3*i+j)) = ?x!j" if j: "j<3" for j
  proof -
    have range: "3*i+j < 3*length A" using i j by arith
    show ?thesis unfolding consecutive_input_def
      by (simp only: packed_index[OF fit i j] if_P[OF range]) (simp add: j)
  qed
  have len: "length ?x=3" by (rule edge_fields(2))
  have all: "?x = [?x!0, ?x!1, ?x!2]"
    by (rule nth_equalityI) (use len in \<open>auto simp: less_Suc_eq numeral_3_eq_3 numeral_2_eq_2\<close>)
  have first: "consecutive_input A f (of_nat (3*i)) = ?x!0" using nth[of 0] by simp
  have tests: "(1::nat)<3" "(2::nat)<3" by simp_all
  show "consecutive (consecutive_input A f) (of_nat i) = ?x"
    by (simp only: consecutive_nat first nth[OF tests(1)] nth[OF tests(2)], rule sym, rule all)
qed

text \<open>Each iteration tests and decrements the counter, computes
  the three addresses and reads the triple. The nine units for
  depositing the three fields are counted by put_fields_cost. At
  zero do the final test and a column-zero write.\<close>

primrec expand_rows ::
   "nat \<Rightarrow> ('w::len2 word \<Rightarrow> 'w word) \<Rightarrow> ('w word \<Rightarrow> 'w word) measured" where
  "expand_rows 0 f = (4, f(cell_addr 1 0 := 0))"
| "expand_rows (Suc n) f =
    (let xs = consecutive f (of_nat n);
         (j,h) = put_fields_cost (of_nat n) xs 3 f;
         (k,g) = expand_rows n h
     in (8+j+k,g))"

lemma expand_step:
  "expand_rows (Suc n) f =
    (let (k,g) = expand_rows n (write_row (of_nat n) (consecutive f (of_nat n)) f)
     in (17+k,g))"
proof -
  have three: "length (consecutive f (of_nat n)) = 3" by (simp add: consecutive_def Let_def)
  show ?thesis by (simp only: expand_rows.simps put_fields_eq write_row_def three Let_def prod.case) simp
qed

lemma prefix_update:
  assumes far: "\<And>j. 0<j \<Longrightarrow> j\<le>k \<Longrightarrow> z\<noteq>cell_addr a j"
  shows "write_prefix a xs k (f(z:=v)) = (write_prefix a xs k f)(z:=v)"
  using far
proof (induction k)
  case 0 show ?case by simp
next
  case (Suc k)
  have ne: "z\<noteq>cell_addr a (Suc k)" by (rule Suc.prems) simp_all
  have old: "write_prefix a xs k (f(z:=v)) = (write_prefix a xs k f)(z:=v)"
    by (rule Suc.IH) (simp add: Suc.prems)
  show ?case by (simp only: write_prefix.simps old fun_upd_twist[OF ne])
qed

lemma rows_update:
  assumes far: "\<And>i j. i<n \<Longrightarrow> 0<j \<Longrightarrow> j\<le>length (xs i) \<Longrightarrow> z\<noteq>cell_addr (of_nat i) j"
  shows "write_rows 0 n xs (f(z:=v)) = (write_rows 0 n xs f)(z:=v)"
  using far
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  have old: "write_rows 0 n xs (f(z:=v)) = (write_rows 0 n xs f)(z:=v)"
    by (rule Suc.IH, rule Suc.prems) simp_all
  show ?case
    by (simp only: write_rows.simps add_0_left old write_row_def, rule prefix_update,
        rule Suc.prems) simp_all
qed

abbreviation deposited where
  "deposited n xs f \<equiv> write_rows 0 n xs (f(cell_addr 1 0 := 0))"

lemma deposit_update:
  fixes f :: "'w::len2 word \<Rightarrow> 'w word"
  assumes fit: "rows_fit TYPE('w) (Suc n)" and pos: "0<j" and size: "j\<le>bank_count"
    and xs: "\<And>i. i<n \<Longrightarrow> length (xs i)\<le>bank_count"
  shows "deposited n xs (f(cell_addr (of_nat n) j := v)) =
    (deposited n xs f)(cell_addr (of_nat n) j := v)"
proof -
  have lt: "n < max_snat LENGTH('w)" using rows_index[OF fit] by simp
  have a: "unat (of_nat n::'w word)\<le>Suc n" by (simp only: small_word[OF lt])
  have b: "unat (1::'w word)\<le>Suc n" by simp
  have ne: "cell_addr (of_nat n::'w word) j \<noteq> cell_addr 1 0"
    using pos by (simp only: cell_unique[OF fit a size b zero_le]) simp
  show ?thesis
  proof (simp only: fun_upd_twist[OF ne], rule rows_update)
    fix i k assume i: "i<n" and k: "0<k" "k\<le>length (xs i)"
    note small = small_word[OF less_trans[OF i lt]]
    have c: "unat (of_nat i::'w word)\<le>Suc n" using i by (simp only: small)
    have l: "k\<le>bank_count" by (rule order_trans[OF k(2) xs[OF i]])
    show "cell_addr (of_nat n::'w word) j \<noteq> cell_addr (of_nat i) k"
      by (simp only: cell_unique[OF fit a size c l])
         (use i in \<open>simp add: word_unat_eq_iff small small_word[OF lt]\<close>)
  qed
qed

lemma deposit_next:
  fixes f :: "'w::len2 word \<Rightarrow> 'w word"
  assumes fit: "rows_fit TYPE('w) (Suc n)"
    and xs: "\<And>i. i<Suc n \<Longrightarrow> length (xs i)\<le>bank_count"
  shows "deposited n xs (write_row (of_nat n) (xs n) f) = deposited (Suc n) xs f"
proof -
  have swap: "deposited n xs (write_prefix (of_nat n) (xs n) k f) =
       write_prefix (of_nat n) (xs n) k (deposited n xs f)" if k: "k\<le>bank_count" for k
    using k
  proof (induction k)
    case 0 show ?case by simp
  next
    case (Suc k)
    have prev: "k\<le>bank_count" using Suc by simp
    have sz: "length (xs i)\<le>bank_count" if "i<n" for i by (rule xs) (use that in simp)
    show ?case
      by (simp only: write_prefix.simps deposit_update[OF fit zero_less_Suc Suc.prems sz]
            Suc.IH[OF prev])
  qed
  show ?thesis
    using swap[OF xs[OF lessI]]
    by (simp only: write_rows.simps add_0_left write_row_def)
qed

lemma preserve_earlier:
  fixes f :: "'w::len2 word \<Rightarrow> 'w word"
  assumes fit: "rows_fit TYPE('w) (Suc n)"
    and xs: "length xs \<le> bank_count" and i: "i<n"
  shows "consecutive (write_row (of_nat n) xs f) (of_nat i) = consecutive f (of_nat i)"
proof -
  have lt: "n < max_snat LENGTH('w)" using rows_index[OF fit] by simp
  have a: "unat (of_nat n::'w word)\<le>Suc n" by (simp only: small_word[OF lt])
  have prior: "3*i+j < row_stride * n" if j: "j<3" for j
  proof -
    have le: "3 \<le> row_stride" by (simp add: row_stride_def bank_count_def)
    have l: "3*i+j < 3*Suc i" using j by simp
    show ?thesis by (rule less_le_trans[OF l mult_le_mono[OF le i[unfolded Suc_le_eq[symmetric]]]])
  qed
  have keep: "write_prefix (of_nat n) xs k f (of_nat (3*i+j)) = f (of_nat (3*i+j))"
    if k: "k\<le>bank_count" and j: "j<3" for k j
    using k
  proof (induction k)
    case 0 show ?case by simp
  next
    case (Suc k)
    have l: "i<Suc n" using i by simp
    have ne: "(of_nat (3*i+j)::'w word) \<noteq> cell_addr (of_nat n) (Suc k)"
    proof
      assume eq: "(of_nat (3*i+j)::'w word) = cell_addr (of_nat n) (Suc k)"
      have "3*i+j = row_stride*n+Suc k"
        using arg_cong[where f=unat, OF eq]
        by (simp only: packed_index[OF fit l j] cell_exact[OF fit a Suc.prems] small_word[OF lt])
      with prior[OF j] show False by simp
    qed
    have prev: "k\<le>bank_count" using Suc.prems by simp
    show ?case by (simp only: write_prefix.simps fun_upd_apply if_not_P[OF ne] Suc.IH[OF prev])
  qed
  have first: "write_row (of_nat n) xs f (of_nat (3*i)) = f (of_nat (3*i))"
    using keep[OF xs, of 0] by (simp add: write_row_def)
  have tests: "(1::nat)<3" "(2::nat)<3" by simp_all
  show ?thesis
    by (simp only: consecutive_nat first keep[OF xs tests(1), folded write_row_def]
        keep[OF xs tests(2), folded write_row_def])
qed

theorem expand_correct:
  fixes f :: "'w::len2 word \<Rightarrow> 'w word"
  assumes fit: "rows_fit TYPE('w) m"
    and src: "\<And>i. i < m \<Longrightarrow> consecutive f (of_nat i) = xs i"
  shows "expand_rows m f = (4 + 17 * m, deposited m xs f)"
  using fit src
proof (induction m arbitrary: f)
  case 0 show ?case by (simp add: fun_upd_def)
next
  case (Suc n)
  have copies: "consecutive f (of_nat i) = xs i" if "i<Suc n" for i
    by (rule Suc.prems(2)[OF that])
  have sz: "length (xs i)\<le>bank_count" if "i<Suc n" for i
    by (simp only: copies[OF that, symmetric]) (simp add: consecutive_def Let_def bank_count_def)
  let ?h = "write_row (of_nat n) (xs n) f"
  have prev: "rows_fit TYPE('w) n" by (rule rows_fit_mono[OF Suc.prems(1)]) simp
  have old: "consecutive ?h (of_nat i) = xs i" if "i<n" for i
    using preserve_earlier[OF Suc.prems(1) sz[OF lessI] that, of f] copies[of i] that by simp
  have step: "expand_rows n ?h = (4 + 17*n, deposited (Suc n) xs f)"
    by (rule trans[OF Suc.IH[OF prev old]], assumption,
        rule arg_cong[where f="Pair (4+17*n)"], rule deposit_next[OF Suc.prems(1) sz], assumption)
  show ?case
    by (simp only: expand_step copies[OF lessI] step prod.case) (simp add: fun_upd_def)
qed

definition stage_input ::
  "'w::len2 word \<Rightarrow> ('w word \<Rightarrow> 'w word) \<Rightarrow> 'w flat_store measured" where
  "stage_input m f = (let (k,g) = expand_rows (unat m) f
     in (3+k, \<lparr>num_blocks = (if m = 0 then 0 else 1), high_water = m, ram_cells = g\<rparr>))"

lemma stage_input_eq:
  fixes f :: "'w::len2 word \<Rightarrow> 'w word"
  assumes fit: "rows_fit TYPE('w) (length A)" and src: "packed_input A f"
  shows "stage_input (of_nat (length A)) f =
      (7 + 17 * length A, flat_input TYPE('w) A f)"
proof -
  have sz: "unat (of_nat (length A)::'w word) = length A"
    by (rule small_word[OF rows_index[OF fit]])
  have zero: "((of_nat (length A)::'w word)=0) = (A=[])"
    by (simp only: word_unat_eq_iff sz) simp
  have row: "consecutive f (of_nat i) =
       write_fields ((word_edges A::'w word_edge list)!i)" if "i < length A" for i
    using src that unfolding packed_input_def by blast
  have copied: "expand_rows (length A) f =
       (4 + 17 * length A, deposited (length A)
          (\<lambda>i. write_fields ((word_edges A::'w word_edge list)!i)) f)"
    by (rule expand_correct[OF fit], rule row, assumption)
  show ?thesis
    by (simp only: stage_input_def sz copied prod.case zero flat_input_def) (simp add: fun_upd_def)
qed

end
