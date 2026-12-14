section \<open>Flat words for array elements and handles\<close>
theory Word_Cells
  imports "Mikan_Array_Memory.Read_Block"
begin

text \<open>Words and products of words are the value types of the target
  arrays. The number of fields depends only on the static type.\<close>

class ram_fields =
  fixes field_count :: "'a itself \<Rightarrow> nat"
    and field_list :: "'a \<Rightarrow> nat list"
    and from_fields :: "nat list \<Rightarrow> 'a"

instantiation word :: (len) ram_fields
begin
definition "field_count_word (_::'a word itself) = (1::nat)"
definition "field_list_word (x::'a word) = [unat x]"
definition "from_fields_word xs = (of_nat (hd xs)::'a word)"
instance ..
end

instantiation prod :: (ram_fields, ram_fields) ram_fields
begin
definition "field_count_prod (_::('a\<times>'b) itself) = field_count TYPE('a) + field_count TYPE('b)"
definition "field_list_prod (x::'a\<times>'b) = field_list (fst x) @ field_list (snd x)"
definition "from_fields_prod xs = ((from_fields (take (field_count TYPE('a)) xs),
     from_fields (drop (field_count TYPE('a)) xs))::'a\<times>'b)"
instance ..
end

type_synonym 'w handle_words = "'w word \<times> 'w word"

definition handle_of :: "base_llvm_ptr \<Rightarrow> 'w::len handle_words" where
  "handle_of p = (case p of RP_NULL \<Rightarrow> (0,0)
      | RP_ADDR (ADDR k (BADDR j _)) \<Rightarrow> (of_nat (Suc k), word_of_int j))"

definition word_handle :: "'a::llvm_rep ptr \<Rightarrow> 'w::len handle_words" where
  "word_handle p = handle_of (llvm_ptr.the_ptr (the_raw_ptr p))"

definition handle_rel :: "'a::llvm_rep ptr \<Rightarrow> 'w::len handle_words \<Rightarrow> bool" where
  "handle_rel p q \<longleftrightarrow> word_handle p = q"

fun flatten_value :: "base_llvm_val \<Rightarrow> 'w::len word list" where
  "flatten_value (PRIMITIVE (PV_INT x)) = [word_of_int (lint_to_uint x)]"
| "flatten_value (PRIMITIVE (PV_PTR p)) = [fst (handle_of p),snd (handle_of p)]"
| "flatten_value (PAIR x y) = flatten_value x @ flatten_value y"

definition write_fields :: "'a::ram_fields \<Rightarrow> 'w::len word list" where
  "write_fields x = map of_nat (field_list x)"

definition read_fields :: "'w::len word list \<Rightarrow> 'a::ram_fields" where
  "read_fields xs = from_fields (map unat xs)"

definition value_words :: "'a::llvm_rep \<Rightarrow> 'w::len word list" where
  "value_words x = flatten_value (llvm_val.the_val (to_val x))"

definition word_codec :: "'w::len itself \<Rightarrow> ('a::llvm_rep \<Rightarrow> 'b::ram_fields \<Rightarrow> bool) \<Rightarrow> bool" where
  "word_codec TYPE('w) R \<longleftrightarrow>
   ((\<forall>x. let u = (value_words x::'w word list) in
       length u = field_count TYPE('b) \<and> R x (read_fields u)) \<and>
    (\<forall>x y. R x y \<longrightarrow> (value_words x::'w word list) = write_fields y) \<and>
    (value_words (init::'a)::'w word list) = replicate (field_count TYPE('b)) 0)"

lemma handle_root [simp]:
  "word_handle (PTR (block_root k)) = (of_nat (Suc k),0)"
  "word_handle null = (0,0)"
  by (simp_all add: word_handle_def handle_of_def this_addr_baddr_def null_def llvm_null_def)

lemma value_pair [simp]: "value_words (x,y) = value_words x @ value_words y"
  by (simp add: value_words_def to_val_prod_def llvm_pair_def)

lemma value_handle [simp]:
  "value_words p = [fst (word_handle p),snd (word_handle p)]"
  by (simp add: value_words_def to_val_ptr_def llvm_ptr_def word_handle_def)

lemma value_word [simp]:
  "value_words (x::'a::len word) = [of_nat (unat x)]"
  by (simp add: value_words_def to_val_word_def llvm_int_def uint_const)

lemma write_pair [simp]: "write_fields (x,y) = write_fields x @ write_fields y"
  by (simp add: write_fields_def field_list_prod_def)

lemma read_pair:
  assumes "length xs = field_count TYPE('a::ram_fields)"
  shows "read_fields (xs@ys) = ((read_fields xs,read_fields ys)::'a\<times>'b::ram_fields)"
  by (simp add: read_fields_def from_fields_prod_def assms[symmetric])

lemma handle_codec:
  "word_codec TYPE('w::len) (handle_rel :: 'a::llvm_rep ptr \<Rightarrow> 'w handle_words \<Rightarrow> bool)"
  by (simp add: word_codec_def handle_rel_def Let_def field_count_prod_def field_count_word_def
    read_fields_def from_fields_prod_def from_fields_word_def write_fields_def
    field_list_prod_def field_list_word_def)

lemma scalar_codec:
  assumes "LENGTH('a::len) \<le> LENGTH('w::len)"
  shows "word_codec TYPE('w) ((=)::'a word \<Rightarrow> _)"
proof -
  have up: "is_up (ucast :: 'a word \<Rightarrow> 'w word)" using assms by (simp add: is_up)
  show ?thesis
    by (simp add: word_codec_def Let_def field_count_word_def read_fields_def from_fields_word_def
      write_fields_def field_list_word_def ucast_up_ucast_id[OF up])
qed

lemma pair_codec:
  assumes a: "word_codec TYPE('w::len) (R::'a::llvm_rep \<Rightarrow> 'b::ram_fields \<Rightarrow> bool)"
    and b: "word_codec TYPE('w) (S::'c::llvm_rep \<Rightarrow> 'd::ram_fields \<Rightarrow> bool)"
  shows "word_codec TYPE('w) (rel_prod R S)"
proof -
  have len: "length (value_words x::'w word list) = field_count TYPE('b)" for x::'a
    using a by (auto simp: word_codec_def Let_def)
  show ?thesis using a b
    by (auto simp: word_codec_def field_count_prod_def Let_def read_pair[OF len] replicate_add)
qed

end
