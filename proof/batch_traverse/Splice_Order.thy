section \<open>Reading the two input tables in lockstep\<close>
theory Splice_Order
  imports Emit_W
begin

text \<open>The following list describes the order of the calls. It is a
  proof device. The program scans the outer table and consumes a child
  precisely when the next outer index is twice the next child index.\<close>

datatype row_action = Descend "nat set" nat "nat set" | Separator "nat set"

fun action_kids where
  "action_kids (Descend P e A) = [(P,e)]"
| "action_kids (Separator A) = []"

fun action_set where
  "action_set (Descend P e A) = A"
| "action_set (Separator A) = A"

abbreviation "action_keys ts \<equiv> concat (map action_kids ts)"

fun aligned_rows where
  "aligned_rows (i::nat) (j::nat) [] = True"
| "aligned_rows i j (Descend P e A # ts) = (2*j = i \<and> aligned_rows (Suc i) (Suc j) ts)"
| "aligned_rows i j (Separator A # ts) = (2*j = Suc i \<and> aligned_rows (Suc i) j ts)"

fun row_order where
  "row_order [] os = []"
| "row_order ((P,e)#ks) [] = []"
| "row_order ((P,e)#ks) [A] = [Descend P e A]"
| "row_order ((P,e)#ks) (A#Z#os) = Descend P e A # Separator Z # row_order ks os"

lemma row_order_fields:
  assumes len: "Suc (length os) = 2 * length ks"
  shows "action_keys (row_order ks os) = ks \<and> map action_set (row_order ks os) = os \<and>
    aligned_rows (2*j) j (row_order ks os)"
  using len
proof (induction ks os arbitrary: j rule: row_order.induct)
  case (3 P e ks A)
  have "ks = []" using "3.prems" by (cases ks) auto
  then show ?case by simp
next
  case (4 P e ks A Z os)
  have l: "Suc (length os) = 2 * length ks" using "4.prems" by simp
  show ?case using "4.IH"[OF l, of "Suc j"] by simp
qed simp_all

lemma aligned_after:
  assumes a: "aligned_rows i j (ts @ rest)"
  shows "aligned_rows (i+length ts) (j+length (action_keys ts)) rest"
  using a
proof (induction ts arbitrary: i j)
  case (Cons t ts) then show ?case by (cases t; simp; fastforce)
qed simp

lemma aligned_index:
  assumes a: "aligned_rows 0 0 ts" and i: "i < length ts"
  defines "j \<equiv> length (action_keys (take i ts))"
  shows "aligned_rows i j (ts!i # drop (Suc i) ts)"
proof -
  have eq: "take i ts @ (ts!i # drop (Suc i) ts) = ts" by (simp only: Cons_nth_drop_Suc[OF i] append_take_drop_id)
  have al: "aligned_rows 0 0 (take i ts @ (ts!i # drop (Suc i) ts))" unfolding eq by (rule a)
  show ?thesis using aligned_after[OF al] i by (simp add: j_def)
qed

fun block_kids where
  "block_kids f (Descend P e A) = f (P,e)"
| "block_kids f (Separator A) = []"

fun block_sets where
  "block_sets g (Descend P e A) = g (P,e) A"
| "block_sets g (Separator A) = [A]"

fun block_time where
  "block_time h (Descend P e A) = (h (P,e)::nat)"
| "block_time h (Separator A) = 0"

abbreviation "issued f ts \<equiv> concat (map (block_kids f) ts)"
abbreviation "listed g ts \<equiv> concat (map (block_sets g) ts)"
abbreviation "elapsed h ts \<equiv> sum_list (map (block_time h) ts)"

lemma row_order_kids: "issued f ts = concat (map f (action_keys ts))"
  proof (induction ts)
  case (Cons t ts) then show ?case by (cases t) simp_all
qed simp

lemma row_order_price: "elapsed h ts = sum_list (map h (action_keys ts))"
  proof (induction ts)
  case (Cons t ts) then show ?case by (cases t) simp_all
qed simp

lemma row_order_splice:
  "listed g (row_order ks os) = splice_pieces g ks os"
  by (induction ks os rule: row_order.induct) simp_all

end
