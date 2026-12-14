section \<open>Writing consecutive words without disturbing live data\<close>
theory Output_Writes
  imports Output_Zone
begin

primrec put_span ::
    "nat \<Rightarrow> 'w::len2 word list \<Rightarrow> ('w word \<Rightarrow> 'w word) \<Rightarrow> ('w word \<Rightarrow> 'w word) measured" where
  "put_span i [] f = (0,f)"
| "put_span i (x#xs) f =
    charge_eval 2 (put_span (Suc i) xs (f(upper TYPE('w) i := x)))"

lemma span_cost [simp]: "fst (put_span i xs f) = 2 * length xs"
  by (induction xs arbitrary: i f) (simp_all add: charge_eval_def)

abbreviation span_store :: "nat \<Rightarrow> 'w::len2 word list \<Rightarrow> 'w flat_store \<Rightarrow> 'w flat_store" where
  "span_store i xs t \<equiv> t\<lparr>ram_cells := snd (put_span i xs (ram_cells t))\<rparr>"

lemma span_skip:
  fixes f :: "'w::len2 word \<Rightarrow> 'w word"
  assumes skip: "\<And>j. j < length xs \<Longrightarrow> p \<noteq> upper TYPE('w) (i+j)"
  shows "snd (put_span i xs f) p = f p"
  using skip
proof (induction xs arbitrary: i f)
  case Nil show ?case by simp
next
  case (Cons x xs)
  have h: "p \<noteq> upper TYPE('w) i" using Cons.prems[of 0] by simp
  have rest: "p \<noteq> upper TYPE('w) (Suc i+j)" if "j < length xs" for j
    using Cons.prems[of "Suc j"] that by simp
  show ?case using Cons.IH[of "Suc i" "f(upper TYPE('w) i := x)", OF rest]
    by (simp add: h charge_eval_def fun_upd_def)
qed

lemma span_lower:
  fixes t :: "'w::len2 flat_store"
  assumes room: "i + length xs \<le> max_snat LENGTH('w)"
  shows "same_lower t (span_store i xs t)"
proof (unfold same_lower_def, intro conjI allI impI)
  show "num_blocks (span_store i xs t) = num_blocks t"
    "high_water (span_store i xs t) = high_water t" by simp_all
  fix p :: "'w word" assume p: "unat p < max_snat LENGTH('w)"
  have ne: "p \<noteq> upper TYPE('w) (i+j)" if "j < length xs" for j
  proof -
    have l: "i+j < max_snat LENGTH('w)" using room that by arith
    show ?thesis using p by (auto simp: upper_exact[OF l])
  qed
  show "ram_cells (span_store i xs t) p = ram_cells t p" by (simp add: span_skip[OF ne])
qed

lemma span_before:
  fixes t :: "'w::len2 flat_store"
  assumes room: "i+length xs \<le> max_snat LENGTH('w)" and p: "p<i"
  shows "ram_cells (span_store i xs t) (upper TYPE('w) p) = ram_cells t (upper TYPE('w) p)"
proof -
  have ne: "upper TYPE('w) p \<noteq> upper TYPE('w) (i+j)" if "j < length xs" for j
  proof -
    have l: "i+j < max_snat LENGTH('w)" and k: "p < max_snat LENGTH('w)"
      using room that p by arith+
    show ?thesis using p by (simp only: upper_unique[OF k l])
  qed
  show ?thesis by (simp add: span_skip[OF ne])
qed

lemma span_nth:
  fixes f :: "'w::len2 word \<Rightarrow> 'w word"
  assumes room: "i+length xs \<le> max_snat LENGTH('w)" and j: "j < length xs"
  shows "snd (put_span i xs f) (upper TYPE('w) (i+j)) = xs!j"
  using room j
proof (induction xs arbitrary: i f j)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  let ?f = "f(upper TYPE('w) i := x)"
  have tail: "Suc i + length xs \<le> max_snat LENGTH('w)" using Cons.prems(1) by simp
  show ?case
  proof (cases j)
    case 0
    have ne: "upper TYPE('w) i \<noteq> upper TYPE('w) (Suc i + k)" if k: "k < length xs" for k
    proof -
      have a: "i<max_snat LENGTH('w)" and b: "Suc i+k<max_snat LENGTH('w)"
        using k tail by arith+
      show ?thesis by (simp only: upper_unique[OF a b])
    qed
    have at_i: "snd (put_span (Suc i) xs ?f) (upper TYPE('w) i) = ?f (upper TYPE('w) i)"
      by (rule span_skip, rule ne, assumption)
    show ?thesis using at_i by (simp add: 0 charge_eval_def fun_upd_def)
  next
    case (Suc k)
    have k: "k < length xs" using Suc Cons.prems(2) by simp
    show ?thesis using Cons.IH[OF tail k, where f="?f"] by (simp add: Suc charge_eval_def fun_upd_def)
  qed
qed

definition get_span where
  "get_span t i b = map (\<lambda>j. ram_cells t (upper TYPE('w::len2) (i+j))) [0..<b]"

lemma get_span_earlier:
  fixes t :: "'w::len2 flat_store"
  assumes room: "i+length xs \<le> max_snat LENGTH('w)" and p: "p+b\<le>i"
  shows "get_span (span_store i xs t) p b = get_span t p b"
proof (unfold get_span_def, rule map_cong[OF refl])
  fix j assume "j\<in>set [0..<b]"
  then have "p+j<i" using p by simp
  then show "ram_cells (span_store i xs t) (upper TYPE('w) (p+j)) =
        ram_cells t (upper TYPE('w) (p+j))"
    by (rule span_before[OF room])
qed

lemma get_span_written:
  fixes t :: "'w::len2 flat_store"
  assumes room: "i+length xs \<le> max_snat LENGTH('w)"
  shows "get_span (span_store i xs t) i (length xs) = xs"
proof (rule nth_equalityI)
  show "length (get_span (span_store i xs t) i (length xs)) = length xs"
    by (simp add: get_span_def)
  fix j assume "j < length (get_span (span_store i xs t) i (length xs))"
  then have j: "j < length xs" by (simp add: get_span_def)
  show "get_span (span_store i xs t) i (length xs)!j = xs!j"
    by (simp add: get_span_def j span_nth[OF room j])
qed

end
