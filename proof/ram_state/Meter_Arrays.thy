section \<open>Counting the individual field transfers and initialization loop\<close>
theory Meter_Arrays
  imports Meter_Control
begin

text \<open>A field access evaluates the address (a multiplication and
  an addition) and touches one cell. Projections, packing words into
  the result and picking the column number use the static type. The
  following definitions count three steps per field.\<close>

fun fetch_fields ::
    "'w::len flat_store \<Rightarrow> 'w word \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w word list measured" where
  "fetch_fields m a j 0 = (0,[])"
| "fetch_fields m a j (Suc n) =
    (let (k,ys) = fetch_fields m a (Suc j) n
     in (3+k, ram_cells m (cell_addr a (Suc j)) # ys))"

lemma fetch_eq:
  "fetch_fields m a j n =
    (3*n, map (\<lambda>i. ram_cells m (cell_addr a (Suc i))) [j..<j+n])"
proof (induction n arbitrary: j)
  case 0 show ?case by simp
next
  case (Suc n)
  have step: "[j..<j+Suc n] = j # [Suc j..<Suc j+n]"
    by (subst upt_rec) simp
  show ?case by (simp only: fetch_fields.simps Suc.IH step) (simp add: add.commute)
qed

primrec put_fields_cost ::
   "'w::len word \<Rightarrow> 'w word list \<Rightarrow> nat \<Rightarrow> ('w word \<Rightarrow> 'w word) \<Rightarrow> ('w word \<Rightarrow> 'w word) measured" where
  "put_fields_cost a xs 0 f = (0,f)"
| "put_fields_cost a xs (Suc n) f =
    (let (k,g) = put_fields_cost a xs n f
     in (k+3,g(cell_addr a (Suc n) := xs!n)))"

lemma put_fields_eq:
  "put_fields_cost a xs n f = (3*n, write_prefix a xs n f)"
  by (induction n) (simp_all add: fun_upd_def)

text \<open>On each iteration count the test, the row addition and the
  increment. There is also one final test.\<close>

primrec init_cost ::
   "'w::len word \<Rightarrow> 'w word list \<Rightarrow> nat \<Rightarrow> ('w word \<Rightarrow> 'w word) \<Rightarrow> ('w word \<Rightarrow> 'w word) measured" where
  "init_cost a xs 0 f = (1,f)"
| "init_cost a xs (Suc n) f =
    (let (k,g) = init_cost a xs n f;
         (j,h) = put_fields_cost (a+of_nat n) xs (length xs) g
     in (k+3+j,h))"

lemma init_eq:
  "init_cost a xs n f = (1 + n*(3 + 3*length xs), write_rows a n (\<lambda>_. xs) f)"
  by (induction n) (simp_all add: put_fields_eq write_row_def algebra_simps)

text \<open>Resolving an array handle costs five steps. Compute the column
  zero address, load the block start and add the two offsets. A
  nonempty allocation uses six steps outside the loop for the test,
  two register increments and the first column write.\<close>

definition measured_read ::
   "'w::len2 handle_words \<Rightarrow> 'w word \<Rightarrow> ('w,'v::ram_fields) ram_prog" where
  "measured_read p j = M.M (\<lambda>s.
    let (k,xs) = fetch_fields s (ram_address s p j) 0 (field_count TYPE('v))
    in SUCC (read_fields xs) (5+k) s)"

definition measured_write ::
   "'w::len2 handle_words \<Rightarrow> 'w word \<Rightarrow> 'v::ram_fields \<Rightarrow> ('w,'w handle_words) ram_prog" where
  "measured_write p j v = M.M (\<lambda>s.
    let xs = write_fields v;
        (k,g) = put_fields_cost (ram_address s p j) xs (length xs) (ram_cells s)
    in SUCC p (5+k) (s\<lparr>ram_cells := g\<rparr>))"

definition measured_new ::
   "'v::ram_fields itself \<Rightarrow> 'w::len2 word \<Rightarrow> ('w,'w handle_words) ram_prog" where
  "measured_new TYPE('v) n = M.M (\<lambda>s.
    if n=0 then SUCC (0,0) 1 s
    else (let a = num_blocks s + 1; b = high_water s;
              xs = replicate (field_count TYPE('v)) 0;
              (k,g) = init_cost b xs (unat n) ((ram_cells s)(cell_addr a 0 := b))
          in SUCC (a,0) (6+k) (s\<lparr>num_blocks:=a,high_water:=b+n,ram_cells:=g\<rparr>)))"

lemma measured_read_eq:
  "run (measured_read p j::('w::len2,'v::ram_fields) ram_prog) s =
    SUCC (field_load s (ram_address s p j)) (5+3*field_count TYPE('v)) s"
  by (simp add: measured_read_def fetch_eq field_load_def read_row_def)

lemma measured_write_eq:
  fixes p :: "'w::len2 handle_words"
  shows "run (measured_write p j v) s =
    SUCC p (5+3*length (field_list v)) (flat_put s (ram_address s p j) (write_fields v))"
  by (simp add: measured_write_def put_fields_eq flat_put_def write_row_def write_fields_def)

lemma measured_new_eq:
  "run (measured_new TYPE('v::ram_fields) n) s =
    (if n=0 then SUCC (0,0) 1 s
     else SUCC (num_blocks s + 1, 0) (7 + unat n*(3 + 3*field_count TYPE('v)))
             (flat_extend s n (replicate (field_count TYPE('v)) 0)))"
  by (simp add: measured_new_def init_eq flat_extend_def Let_def)

definition fixed_size :: "'v::ram_fields itself \<Rightarrow> bool" where
  "fixed_size TYPE('v) \<longleftrightarrow> (\<forall>v::'v. length (field_list v) = field_count TYPE('v))"

lemma fixed_scalar: "fixed_size TYPE('w::len word)"
  by (simp add: fixed_size_def field_list_word_def field_count_word_def)

lemma fixed_pair:
  assumes "fixed_size TYPE('a::ram_fields)" "fixed_size TYPE('b::ram_fields)"
  shows "fixed_size TYPE('a\<times>'b)"
  using assms by (simp add: fixed_size_def field_list_prod_def field_count_prod_def)

lemma read_budget:
  "f \<le> bank_count \<Longrightarrow> 5 + 3*f \<le> step_rate*2"
  unfolding step_rate_def bank_count_def by arith

lemma new_budget:
  assumes f: "f \<le> bank_count"
  shows "7 + k*(3+3*f) \<le> step_rate*(2+k)"
proof -
  have a: "7 \<le> step_rate*2" by (simp add: step_rate_def)
  have b: "3 + 3*f \<le> step_rate" using f unfolding bank_count_def step_rate_def by arith
  show ?thesis
    by (subst distrib_left[of step_rate 2 k], rule add_mono[OF a])
       (simp only: mult.commute[of step_rate k], rule mult_le_mono2[OF b])
qed

lemma read_meter:
  assumes f: "field_count TYPE('v::ram_fields) \<le> bank_count"
  shows "meter_rel n 0 (ram_nth p j::('w::len2,'v) ram_prog) (measured_read p j)"
  by (auto simp: meter_rel_def ram_nth_def measured_read_eq read_budget[OF f])

lemma write_meter:
  assumes f: "field_count TYPE('v::ram_fields) \<le> bank_count" and x: "fixed_size TYPE('v)"
  shows "meter_rel n 0 (ram_upd p j (v::'v)) (measured_write p j v)"
  using x by (auto simp: meter_rel_def ram_upd_def measured_write_eq fixed_size_def read_budget[OF f])

lemma new_meter:
  assumes f: "field_count TYPE('v::ram_fields) \<le> bank_count"
  shows "meter_rel n 0 (ram_new TYPE('v) k) (measured_new TYPE('v) k)"
proof (cases "k=0")
  case True then show ?thesis by (auto simp: meter_rel_def ram_new_def measured_new_eq step_rate_def)
next
  case False
  have bill: "7 + unat k*(3+3*field_count TYPE('v)) \<le> step_rate*(2+unat k)"
    by (rule new_budget[OF f])
  show ?thesis using bill False by (auto simp: meter_rel_def ram_new_def measured_new_eq)
qed

definition lift1_cost where "lift1_cost f = atom_cost (\<lambda>x. atom_cost (f x))"
definition lift2_cost where "lift2_cost f = atom_cost (\<lambda>x. lift1_cost (f x))"
definition lift3_cost where "lift3_cost f = atom_cost (\<lambda>x. lift2_cost (f x))"

lemma binary_rule:
  "eval_rel 1 (rel_fun (=) (eval_rel 1 (rel_fun (=) (eval_rel 1 (meter_rel n 0)))))
       (ram_binary f) (lift2_cost (ram_binary f))"
  unfolding lift2_cost_def lift1_cost_def by (intro atom_rule rel_funI, hypsubst, rule meter_refl)

lemma read_rule:
  assumes f: "field_count TYPE('v::ram_fields) \<le> bank_count"
  shows "eval_rel 1 (rel_fun (=) (eval_rel 1 (rel_fun (=) (eval_rel 1 (meter_rel n 0)))))
     (ram_nth :: 'w::len2 handle_words \<Rightarrow> 'w word \<Rightarrow> ('w,'v) ram_prog)
     (lift2_cost measured_read)"
  unfolding lift2_cost_def lift1_cost_def
  by (intro atom_rule rel_funI, hypsubst, rule read_meter[OF f])

lemma write_rule:
  assumes f: "field_count TYPE('v::ram_fields) \<le> bank_count" and sz: "fixed_size TYPE('v)"
  shows "eval_rel 1 (rel_fun (=) (eval_rel 1 (rel_fun (=) (eval_rel 1
     (rel_fun (=) (eval_rel 1 (meter_rel n 0)))))))
     (ram_upd :: 'w::len2 handle_words \<Rightarrow> 'w word \<Rightarrow> 'v \<Rightarrow> _) (lift3_cost measured_write)"
  unfolding lift3_cost_def lift2_cost_def lift1_cost_def
  by (intro atom_rule rel_funI, hypsubst, rule write_meter[OF f sz])

lemma new_rule:
  assumes f: "field_count TYPE('v::ram_fields) \<le> bank_count"
  shows "eval_rel 1 (rel_fun (=) (eval_rel 1 (meter_rel n 0)))
     (ram_new TYPE('v)) (lift1_cost (measured_new TYPE('v)))"
  unfolding lift1_cost_def by (intro atom_rule rel_funI, hypsubst, rule new_meter[OF f])

lemma release_rule:
  "eval_rel 1 (rel_fun (=) (eval_rel 1 (meter_rel n 0)))
    ram_release (lift1_cost ram_release)"
  unfolding lift1_cost_def by (intro atom_rule rel_funI, hypsubst, rule meter_refl)

end
