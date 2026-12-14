section \<open>Layout in one array of machine words\<close>
theory Single_Memory
  imports Word_Store
begin

text \<open>The block table and every array share the same address space.
  Row i holds a block start in column zero and the fields of element i
  in the remaining columns. Neither part needs to know the other's size.
  The two counters below live in registers. Only the simulation proof
  uses memory banks, variable-length lists of slots or block lengths.\<close>

record 'a flat_banks =
  num_blocks :: "'a"
  high_water :: "'a"
  ram_cells :: "'a \<Rightarrow> 'a"

type_synonym 'w flat_store = "'w word flat_banks"

definition row_stride :: nat where "row_stride = Suc bank_count"

definition cell_addr :: "'w::len word \<Rightarrow> nat \<Rightarrow> 'w word" where
  "cell_addr a j = of_nat row_stride * a + of_nat j"

definition rows_fit :: "'w::len2 itself \<Rightarrow> nat \<Rightarrow> bool" where
  "rows_fit TYPE('w) n \<longleftrightarrow> row_stride * Suc n < max_snat LENGTH('w)"

lemma rows_fit_mono:
  "rows_fit TYPE('w::len2) n \<Longrightarrow> m \<le> n \<Longrightarrow> rows_fit TYPE('w) m"
  unfolding rows_fit_def by (meson Suc_le_mono le_less_trans mult_le_mono2)

lemma rows_index:
  "rows_fit TYPE('w::len2) n \<Longrightarrow> n < max_snat LENGTH('w)"
  by (simp add: rows_fit_def row_stride_def)

lemma below_next_row:
  "a < b \<Longrightarrow> i \<le> bank_count \<Longrightarrow> row_stride * a + i < row_stride * b"
  by (rule less_le_trans[OF _ mult_le_mono2[of "Suc a" b row_stride]])
     (simp_all add: row_stride_def)

lemma cell_exact:
  fixes a :: "'w::len2 word"
  assumes fit: "rows_fit TYPE('w) n" and a: "unat a \<le> n" and j: "j \<le> bank_count"
  shows "unat (cell_addr a j) = row_stride * unat a + j"
proof -
  have bound: "row_stride * unat a + j < max_snat LENGTH('w)"
    by (rule less_trans[OF below_next_row[OF le_imp_less_Suc[OF a] j] fit[unfolded rows_fit_def]])
  show ?thesis
    using small_word[OF bound] by (simp add: cell_addr_def of_nat_add of_nat_mult)
qed

lemma cell_unique:
  fixes a b :: "'w::len2 word"
  assumes fit: "rows_fit TYPE('w) n" and a: "unat a \<le> n" and i: "i \<le> bank_count"
    and b: "unat b \<le> n" and j: "j \<le> bank_count"
  shows "cell_addr a i = cell_addr b j \<longleftrightarrow> a=b \<and> i=j"
proof -
  have ne: "row_stride * unat a + i \<noteq> row_stride * unat b + j" if "unat a \<noteq> unat b"
    using less_linear[of "unat a" "unat b"] that below_next_row[OF _ i, of "unat a" "unat b"]
      below_next_row[OF _ j, of "unat b" "unat a"] by arith
  show ?thesis
    by (simp only: word_unat_eq_iff cell_exact[OF fit a i] cell_exact[OF fit b j])
       (cases "unat a = unat b", simp, simp add: ne)
qed

definition layout :: "'w::len2 word_store \<Rightarrow> 'w flat_store \<Rightarrow> bool" where
  "layout s m \<longleftrightarrow>
    allocated s = num_blocks m \<and> frontier s = high_water m \<and>
    (\<forall>a. 0 < unat a \<longrightarrow> unat a \<le> unat (allocated s) \<longrightarrow>
         ram_cells m (cell_addr a 0) = starts s a) \<and>
    (\<forall>a j. unat a < unat (frontier s) \<longrightarrow> j < length (slots s a) \<longrightarrow>
         ram_cells m (cell_addr a (Suc j)) = slots s a ! j)"

definition materializes :: "llvm_memory \<Rightarrow> 'w::len2 flat_store \<Rightarrow> bool" where
  "materializes h m \<longleftrightarrow> (\<exists>s. stores h s \<and> layout s m)"

lemma layout_regs:
  "layout s m \<Longrightarrow> num_blocks m = allocated s"
  "layout s m \<Longrightarrow> high_water m = frontier s"
  by (auto simp: layout_def)

lemma materialized_shape:
  assumes "materializes h m"
  shows "unat (num_blocks m) \<le> unat (high_water m)"
proof -
  obtain s where t: "word_table (heap_blocks h) s" and L: "layout s m"
    using assms by (auto simp: materializes_def stores_def)
  show ?thesis using table_shape(1,2)[OF t] by (simp add: layout_regs[OF L])
qed

definition read_row :: "'w::len word flat_banks \<Rightarrow> 'w word \<Rightarrow> nat \<Rightarrow> 'w word list" where
  "read_row m a n = map (\<lambda>i. ram_cells m (cell_addr a (Suc i))) [0..<n]"

lemma layout_read:
  assumes L: "layout s m" and idx: "unat a < unat (frontier s)" and len: "length (slots s a) = n"
  shows "read_row m a n = slots s a"
proof -
  have eq: "ram_cells m (cell_addr a (Suc j)) = slots s a ! j" if "j<n" for j
    using L idx len that unfolding layout_def by blast
  show ?thesis by (rule nth_equalityI) (simp_all add: read_row_def eq len)
qed

lemma layout_start:
  fixes s :: "'w::len2 word_store"
  assumes L: "layout s m" and wt: "word_table bs s" and b: "in_heap bs k xs"
  shows "ram_cells m (cell_addr (of_nat (Suc k)) 0) = starts s (of_nat (Suc k))"
proof -
  have k: "Suc k \<le> length bs" using b by (simp add: in_heap_def)
  have eq: "unat (of_nat (Suc k)::'w word) = Suc k"
    by (rule small_word[OF le_less_trans[OF k le_less_trans[OF table_shape(2,3)[OF wt]]]])
  show ?thesis using L k eq table_shape(1)[OF wt] unfolding layout_def by force
qed

text \<open>A store of a product compiles to one indexed write per field.
  The field count and all projections are static at each use.\<close>

fun write_prefix ::
  "'w::len word \<Rightarrow> 'w word list \<Rightarrow> nat \<Rightarrow> ('w word \<Rightarrow> 'w word) \<Rightarrow> 'w word \<Rightarrow> 'w word" where
  "write_prefix a xs 0 f = f"
| "write_prefix a xs (Suc n) f = (write_prefix a xs n f)(cell_addr a (Suc n) := xs!n)"

definition write_row where "write_row a xs f = write_prefix a xs (length xs) f"

lemma write_prefix_at:
  fixes a b :: "'w::len2 word"
  assumes fit: "rows_fit TYPE('w) N" and a: "unat a \<le> N" and n: "n \<le> bank_count"
    and b: "unat b \<le> N" and j: "j \<le> bank_count"
  shows "write_prefix a xs n f (cell_addr b j) =
    (if a=b \<and> 0<j \<and> j\<le>n then xs!(j-1) else f (cell_addr b j))"
  using n
proof (induction n)
  case 0 then show ?case by auto
next
  case (Suc n)
  have prev: "n\<le>bank_count" using Suc.prems by simp
  show ?case
    by (simp only: write_prefix.simps fun_upd_apply cell_unique[OF fit b j a Suc.prems]
          Suc.IH[OF prev]) (auto split: if_splits)
qed

lemma write_row_at:
  fixes a b :: "'w::len2 word"
  assumes fit: "rows_fit TYPE('w) N" and a: "unat a \<le> N" and xs: "length xs \<le> bank_count"
    and b: "unat b \<le> N" and j: "j \<le> bank_count"
  shows "write_row a xs f (cell_addr b j) =
    (if a=b \<and> 0<j \<and> j\<le>length xs then xs!(j-1) else f (cell_addr b j))"
  by (simp only: write_row_def write_prefix_at[OF fit a xs b j])

definition flat_put :: "'w::len flat_store \<Rightarrow> 'w word \<Rightarrow> 'w word list \<Rightarrow> 'w flat_store" where
  "flat_put m a xs = m\<lparr>ram_cells := write_row a xs (ram_cells m)\<rparr>"

lemma flat_put_regs [simp]:
  "num_blocks (flat_put m a xs) = num_blocks m"
  "high_water (flat_put m a xs) = high_water m"
  "ram_cells (flat_put m a xs) = write_row a xs (ram_cells m)"
  by (simp_all add: flat_put_def)

lemma layout_put:
  fixes s :: "'w::len2 word_store"
  assumes L: "layout s m" and st: "stores h s" and fit: "rows_fit TYPE('w) (unat (frontier s))"
    and a: "unat a < unat (frontier s)" and xs: "length xs \<le> bank_count"
  shows "layout (put_slot s a xs) (flat_put m a xs)"
proof -
  have blocks: "unat (allocated s) \<le> unat (frontier s)"
    using st unfolding stores_def word_table_def by simp
  have bank: "banks_fit (put_slot s a xs)"
    using st xs by (simp add: stores_def banks_put)
  note wr = write_row_at[OF fit less_imp_le[OF a] xs]
  show ?thesis
    unfolding layout_def
  proof (intro conjI allI impI)
    show "allocated (put_slot s a xs) = num_blocks (flat_put m a xs)"
      "frontier (put_slot s a xs) = high_water (flat_put m a xs)"
      by (simp_all add: layout_regs[OF L])
    fix b :: "'w word" assume lo: "0<unat b" and hi: "unat b \<le> unat (allocated (put_slot s a xs))"
    have b: "unat b \<le> unat (frontier s)" using blocks hi by simp
    have head: "ram_cells m (cell_addr b 0) = starts s b"
      using L lo hi unfolding layout_def put_fields by blast
    show "ram_cells (flat_put m a xs) (cell_addr b 0) = starts (put_slot s a xs) b"
      by (simp add: put_slot_def wr[OF b] head)
  next
    fix b j assume b: "unat b < unat (frontier (put_slot s a xs))"
      and j: "j < length (slots (put_slot s a xs) b)"
    have be: "unat b \<le> unat (frontier s)" using b by simp
    have je: "Suc j \<le> bank_count" using less_le_trans[OF j spec[OF bank[unfolded banks_fit_def], of b]] by simp
    have old: "ram_cells m (cell_addr b (Suc j)) = slots s b ! j" if "a\<noteq>b"
      using b j L that by (auto simp: layout_def)
    show "ram_cells (flat_put m a xs) (cell_addr b (Suc j)) = slots (put_slot s a xs) b ! j"
      using j by (simp only: flat_put_regs wr[OF be je]) (cases "a=b", simp_all add: old)
  qed
qed

text \<open>Allocation and input preparation traverse the new rows once.
  The counter visits each index in increasing order.\<close>

fun write_rows :: "'w::len word \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'w word list) \<Rightarrow>
    ('w word \<Rightarrow> 'w word) \<Rightarrow> 'w word \<Rightarrow> 'w word" where
  "write_rows a 0 xs f = f"
| "write_rows a (Suc n) xs f = write_row (a+of_nat n) (xs n) (write_rows a n xs f)"

lemma row_offset:
  fixes a :: "'w::len2 word"
  assumes fit: "rows_fit TYPE('w) N" and limit: "unat a + n \<le> N"
  shows "unat (a+of_nat n) = unat a + n"
  using small_word[OF le_less_trans[OF limit rows_index[OF fit]]] by (simp add: of_nat_add)

lemma write_rows_keep:
  fixes a b :: "'w::len2 word"
  assumes fit: "rows_fit TYPE('w) N" and limit: "unat a + n \<le> N"
    and xs: "\<And>k. k<n \<Longrightarrow> length (xs k) \<le> bank_count"
    and b: "unat b \<le> N" and j: "j \<le> bank_count"
    and keep: "j=0 \<or> unat b < unat a"
  shows "write_rows a n xs f (cell_addr b j) = f (cell_addr b j)"
  using limit xs
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  have prev: "unat a + n \<le> N" using Suc.prems by simp
  have x: "length (xs n) \<le> bank_count" by (rule Suc.prems(2)) simp
  have idx: "unat (a+of_nat n) \<le> N" by (simp only: row_offset[OF fit prev] prev)
  have no: "\<not> (a+of_nat n=b \<and> 0<j \<and> j\<le>length (xs n))"
    using keep by (simp only: word_unat_eq_iff row_offset[OF fit prev]) arith
  have rest: "write_rows a n xs f (cell_addr b j) = f (cell_addr b j)"
    by (rule Suc.IH[OF prev], rule Suc.prems(2)) simp
  show ?case
    by (simp only: write_rows.simps write_row_at[OF fit idx x b j] if_not_P[OF no] rest)
qed

lemma write_rows_data:
  fixes a b :: "'w::len2 word"
  assumes fit: "rows_fit TYPE('w) N" and limit: "unat a + n \<le> N"
    and xs: "\<And>k. k<n \<Longrightarrow> length (xs k) \<le> bank_count"
    and i: "i<n" and offset: "unat b = unat a + i" and j: "j < length (xs i)"
  shows "write_rows a n xs f (cell_addr b (Suc j)) = xs i ! j"
  using limit xs i
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  have prev: "unat a + n \<le> N" using Suc.prems by simp
  have x: "length (xs n) \<le> bank_count" by (rule Suc.prems(2)) simp
  have idx: "unat (a+of_nat n) \<le> N" by (simp only: row_offset[OF fit prev] prev)
  have b: "unat b \<le> N" using offset Suc.prems by arith
  have field: "Suc j \<le> bank_count" using less_le_trans[OF j Suc.prems(2)[OF Suc.prems(3)]] by simp
  have same: "a+of_nat n=b \<longleftrightarrow> i=n"
    by (simp only: word_unat_eq_iff row_offset[OF fit prev] offset) arith
  show ?case
  proof (cases "i=n")
    case True
    show ?thesis using j True
      by (simp only: write_rows.simps write_row_at[OF fit idx x b field] same) simp
  next
    case False
    have earlier: "i<n" using False Suc.prems(3) by simp
    show ?thesis
      by (simp only: write_rows.simps write_row_at[OF fit idx x b field] same False if_not_P simp_thms,
           rule Suc.IH[OF prev _ earlier], rule Suc.prems(2)) simp
  qed
qed

definition flat_extend :: "'w::len flat_store \<Rightarrow> 'w word \<Rightarrow> 'w word list \<Rightarrow> 'w flat_store" where
  "flat_extend m n xs = m\<lparr>
    num_blocks := num_blocks m + 1,
    high_water := high_water m + n,
    ram_cells := write_rows (high_water m) (unat n) (\<lambda>_. xs)
       ((ram_cells m)(cell_addr (num_blocks m+1) 0 := high_water m))\<rparr>"

lemma flat_extend_regs [simp]:
  "num_blocks (flat_extend m n xs) = num_blocks m + 1"
  "high_water (flat_extend m n xs) = high_water m + n"
  "ram_cells (flat_extend m n xs) = write_rows (high_water m) (unat n) (\<lambda>_. xs)
       ((ram_cells m)(cell_addr (num_blocks m+1) 0 := high_water m))"
  by (simp_all add: flat_extend_def)

lemma layout_extend:
  fixes s :: "'w::len2 word_store"
  assumes L: "layout s m" and st: "stores h s"
    and fit: "rows_fit TYPE('w) (unat (frontier s) + unat n)"
    and pos: "0 < unat n" and size: "length xs \<le> bank_count"
  shows "layout (extend_store s n xs) (flat_extend m n xs)"
proof -
  let ?N = "unat (frontier s) + unat n"
  let ?id = "allocated s + 1"
  let ?s = "extend_store s n xs"
  let ?m = "flat_extend m n xs"
  let ?f = "(ram_cells m)(cell_addr ?id 0 := frontier s)"
  have wt: "word_table (heap_blocks h) s" and bf: "banks_fit s"
    using st by (simp_all add: stores_def)
  have bank: "banks_fit ?s" by (rule banks_extend[OF bf size])
  have inc: "unat ?id = Suc (unat (allocated s))"
    using next_exact[OF wt pos rows_index[OF fit]] by (simp only: table_shape(1)[OF wt])
  have blocks: "unat ?id \<le> ?N" using inc pos table_shape(1,2)[OF wt] by arith
  have top: "unat (frontier s + n) = ?N" by (rule advance_word[OF rows_index[OF fit]])
  have writes: "ram_cells ?m = write_rows (frontier s) (unat n) (\<lambda>_. xs) ?f"
    by (simp add: layout_regs[OF L])
  note keep = write_rows_keep[where xs="\<lambda>_. xs" and a="frontier s" and n="unat n" and f="?f",
      OF fit order_refl size]
  show ?thesis unfolding layout_def
  proof (intro conjI allI impI)
    show "allocated ?s = num_blocks ?m" "frontier ?s = high_water ?m"
      by (simp_all add: layout_regs[OF L])
    fix b :: "'w word"
    assume lo: "0 < unat b" and hi: "unat b \<le> unat (allocated ?s)"
    have b: "unat b \<le> ?N" using hi blocks by simp
    have old: "ram_cells m (cell_addr b 0) = starts s b" if "b\<noteq>?id"
    proof -
      have bound: "unat b \<le> unat (allocated s)"
        using hi that unfolding extend_fields word_unat_eq_iff inc by arith
      show ?thesis using L lo bound unfolding layout_def by blast
    qed
    have key: "cell_addr b 0 = cell_addr ?id 0 \<longleftrightarrow> b = ?id"
      by (simp add: cell_unique[OF fit b _ blocks])
    show "ram_cells ?m (cell_addr b 0) = starts ?s b"
      by (simp only: writes keep[OF b zero_le disjI1[OF refl]] fun_upd_apply extend_fields key)
         (cases "b=?id", simp_all add: old)
  next
    fix b j assume b: "unat b < unat (frontier ?s)" and j: "j < length (slots ?s b)"
    have hi: "unat b < ?N" using b by (simp add: top)
    have field: "Suc j \<le> bank_count"
      using less_le_trans[OF j spec[OF bank[unfolded banks_fit_def], of b]] by simp
    have row_eq: "slots ?s b = (if unat (frontier s) \<le> unat b then xs else slots s b)"
      by (simp only: extend_fields fill_slots_def word_le_nat_alt word_less_nat_alt top hi simp_thms)
    show "ram_cells ?m (cell_addr b (Suc j)) = slots ?s b ! j"
    proof (cases "unat (frontier s) \<le> unat b")
      case True
      let ?i = "unat b - unat (frontier s)"
      have i: "?i<unat n" "unat b=unat (frontier s)+?i" using True hi by arith+
      have fld: "j<length xs" using row_eq True j by simp
      show ?thesis
        by (simp only: writes row_eq if_P[OF True],
            rule write_rows_data[where xs="\<lambda>_. xs" and a="frontier s" and n="unat n",
              OF fit order_refl size i fld])
    next
      case False
      have below: "unat b < unat (frontier s)" using False by simp
      have fld: "j<length (slots s b)" using row_eq False j by simp
      have old: "ram_cells m (cell_addr b (Suc j)) = slots s b ! j"
        using L below fld unfolding layout_def by blast
      have apart: "cell_addr b (Suc j) \<noteq> cell_addr ?id 0"
        by (simp add: cell_unique[OF fit less_imp_le[OF hi] field blocks])
      show ?thesis by (simp only: writes keep[OF less_imp_le[OF hi] field disjI2[OF below]]
          fun_upd_apply if_not_P[OF apart] old row_eq if_not_P[OF False])
    qed
  qed
qed

end
