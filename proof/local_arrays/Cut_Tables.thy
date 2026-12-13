section \<open>Shared storage for local and wide cuts\<close>
theory Cut_Tables
  imports "Mikan_Local_Plan.Local_Heavy_W" "Mikan_Local_Plan.Local_Side_W"
begin

type_synonym wouter_array = "(nat \<times> nat list) option list"
abbreviation "wouter_array_assn TY \<equiv> eoarray_assn (snat_assn' TY \<times>\<^sub>a vs_assn TY)"

abbreviation "wbcw TY \<equiv> snat_assn' TY"
abbreviation "wbcv TY \<equiv> wgs_nat TY"

lemma sorted_set_list: "sorted_wrt (<) Ps \<Longrightarrow> sorted_list_of_set (set Ps) = Ps"
  by (simp add: sorted_list_of_set_sort_remdups strict_sorted_iff distinct_remdups_id sorted_sort_id)

abbreviation "cut_buffer n zs \<equiv> (length zs, map Some zs @ replicate (n-length zs) None)"

fun number_cores :: "nat \<Rightarrow> 'a list \<Rightarrow> (nat option \<times> 'a) list" where
  "number_cores i [] = []"
| "number_cores i [A] = [(Some i,A)]"
| "number_cores i (A#B#xs) = (Some i,A)#(None,B)#number_cores (Suc i) xs"

lemma number_cores_pieces:
  fixes tr :: "'v cuts"
  shows "number_cores i (pieces w tr @ rest) =
    map (map_prod (map_option ((+) i)) id) (tagged_pieces w tr) @
    (case rest of [] \<Rightarrow> [] | B#xs \<Rightarrow> (None,B)#number_cores (i + length (leaves tr)) xs)"
proof (induction tr arbitrary: i rest)
  case (Leaf A)
  then show ?case by (cases rest) simp_all
next
  case (Cut h r lo hi)
  have opt: "map_option ((+) i) (map_option ((+) j) a) = map_option ((+) (i+j)) a"
    for i j :: nat and a by (cases a) (simp_all add: add.assoc)
  have shift: "map_prod (map_option ((+) i)) id \<circ> map_prod (map_option ((+) j)) id =
     (map_prod (map_option ((+) (i+j))) id :: nat option \<times> 'v set \<Rightarrow> _)" for i j :: nat
    by (auto simp: fun_eq_iff map_prod_def opt)
  show ?case by (cases rest;
      simp only: pieces.simps tagged_pieces.simps leaves.simps append_assoc append_Cons
        Cut.IH list.case map_append list.map map_map shift length_append add.assoc;
      simp add: id_def add.assoc[symmetric])
qed

lemma number_cores_exact: "number_cores 0 (pieces w tr) = tagged_pieces w tr"
proof -
  have opt: "map_option ((+) (0::nat)) a = a" for a by (cases a) simp_all
  have id0: "map_prod (map_option ((+) 0)) id = (id :: nat option \<times> 'v \<Rightarrow> _)"
    by (auto simp: fun_eq_iff map_prod_def opt)
  show ?thesis using number_cores_pieces[of 0 w tr "[]"] by (simp add: id0)
qed

fun core_prefix :: "nat \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> (nat \<times> 'a) list" where
  "core_prefix j 0 xs = map (Pair 0) xs"
| "core_prefix j (Suc n) [] = []"
| "core_prefix j (Suc n) [A] = [(Suc j,A)]"
| "core_prefix j (Suc n) (A#B#xs) = (Suc j,A)#(0,B)#core_prefix (Suc j) n xs"

lemma core_values: "map snd (core_prefix j i xs) = xs"
  by (induction j i xs rule: core_prefix.induct) (simp_all add: comp_def)

lemma core_length [simp]: "length (core_prefix j i xs) = length xs"
  using arg_cong[OF core_values[of j i xs], of length] by simp

lemma core_next:
  assumes "2*i < length xs"
  shows "core_prefix j (Suc i) xs = (core_prefix j i xs)[2*i := (Suc (j+i),xs ! (2*i))]"
  using assms
proof (induction i arbitrary: j xs)
  case 0
  obtain A ys where xs: "xs = A#ys" using 0 by (cases xs) auto
  show ?case by (cases ys) (simp_all add: xs)
next
  case (Suc i)
  obtain A zs where "xs = A#zs" using Suc.prems by (cases xs) auto
  then obtain B ys where xs: "xs = A#B#ys" using Suc.prems by (cases zs) auto
  have "2*i < length ys" using Suc.prems by (simp add: xs)
  then show ?case using Suc.IH by (simp add: xs)
qed

definition decode_core where
  "decode_core z = (if fst z = (0::nat) then None else Some (fst z - 1),snd z)"

lemma core_decode:
  "length xs \<le> 2*n \<Longrightarrow> map decode_core (core_prefix j n xs) = number_cores j xs"
  by (induction j n xs rule: core_prefix.induct) (simp_all add: decode_core_def)

end
