section \<open>Successful array primitives on the LLVM block list\<close>
theory LLVM_Array_Steps
  imports RAM_Refinement
begin

abbreviation heap_of :: "block_list \<Rightarrow> llvm_memory" where
  "heap_of bs \<equiv> LLVM_MEMORY (MEMORY bs)"

lemma heap_expand: "heap_of (heap_blocks h) = h"
  proof -
  obtain bs where "h=heap_of bs" by (metis llvm_memory.exhaust memory.exhaust)
  then show ?thesis by simp
qed

abbreviation element_ptr :: "nat \<Rightarrow> int \<Rightarrow> 'a::llvm_rep ptr" where
  "element_ptr k j \<equiv> PTR (LLVM_PTR (RP_ADDR (ADDR k (BADDR j []))))"

lemma allocation_step:
  fixes n :: "'w::len word"
  assumes "unat n > 0"
  shows "run (ll_malloc TYPE('a::llvm_rep) n) (heap_of bs) =
    SUCC (PTR (block_root (length bs))) (cost ''malloc'' (unat n))
       (heap_of (bs@[Some (replicate (unat n) (llvm_val.the_val (to_val (init::'a))))]))"
  using assms by (auto simp: ll_malloc_def run_simps Monad.consume_def llvm_allocn_def
       llvm_zoom_base_def ab.ba_allocn_def ab.ba.alloc_def ab.init_def split: option.splits if_splits)

lemma offset_step:
  assumes "run (ll_ofs_ptr p j) (heap_of bs) = SUCC q c h"
  obtains k i xs where "p=element_ptr k i" "q=element_ptr k (i+sint j)"
    "in_heap bs k xs" "0 \<le> i+sint j" "i+sint j \<le> int (length xs)"
    "c = cost ''ofs_ptr'' 1" "h = heap_of bs"
proof -
  obtain r where p: "p=PTR (LLVM_PTR r)" by (cases p; metis llvm_ptr.exhaust)
  show thesis using assms that
    apply (cases r)
    by (auto simp: p ll_ofs_ptr_def Monad.consume_def llvm_checked_idx_ptr_def
       llvm_zoom_base_def ab.checked_idx_ptr_def ab.checked_idx_baddr_def ab.check_addr_def
       ab.ba.lens_of_bi_def run_simps in_heap_def Let_def list_update_same_conv
       split: addr.splits baddr.splits option.splits if_splits)
qed

lemma release_step:
  assumes "run (ll_free p) (heap_of bs) = SUCC x c h"
  obtains k xs where "p=PTR (block_root k)" "in_heap bs k xs" "x=()"
    "c=cost ''free'' 1" "h=heap_of (bs[k:=None])"
proof -
  obtain r where p: "p=PTR (LLVM_PTR r)" by (cases p; metis llvm_ptr.exhaust)
  show thesis using assms that
    apply (cases r)
    by (auto simp: p ll_free_def Monad.consume_def llvm_free_def llvm_zoom_base_def
        ab.ba.free_def Let_def run_simps in_heap_def split: addr.splits option.splits if_splits)
qed

lemma load_step:
  assumes "run (ll_load (element_ptr k j)) (heap_of bs) = SUCC (x::'a::llvm_rep) c h"
    and b: "in_heap bs k xs" "0\<le>j"
  shows "nat j < length xs" "llvm_val.the_val (to_val x) = xs!nat j"
    "c=cost ''load'' 1" "h=heap_of bs"
  using assms
  by (auto simp: ll_load_def Monad.consume_def llvm_load_def llvm_zoom_base_def
       block_allocator1.load_def ab.load_def ab.ba.lens_of_bi_def run_simps vload_def
       checked_from_val_def in_heap_def list_update_same_conv
       split: option.splits if_splits)

lemma store_step:
  assumes "run (ll_store x (element_ptr k j)) (heap_of bs) = SUCC u c h"
    and b: "in_heap bs k xs" "0\<le>j"
  shows "nat j < length xs" "c=cost ''store'' 1"
    "h=heap_of (bs[k:=Some (xs[nat j:=llvm_val.the_val (to_val x)])])"
  using assms
  by (auto simp: ll_store_def Monad.consume_def llvm_store_def llvm_load_def llvm_zoom_base_def
       block_allocator1.load_def ab.load_def ab.ba.lens_of_bi_def run_simps vload_def
       llvm_store_unchecked_def block_allocator1.store_def ab.store_def vstore_def
       in_heap_def list_update_same_conv split: option.splits if_splits)

lemma source_read:
  assumes read: "run (array_nth p j) h = SUCC x c h'"
  obtains k i xs where "p=element_ptr k i" "in_heap (heap_blocks h) k xs"
    "0 \<le> i+sint j" "nat (i+sint j) < length xs"
    "llvm_val.the_val (to_val x) = xs!nat (i+sint j)" "h'=h" "charges c=2"
proof -
  obtain q a g b where step: "run (ll_ofs_ptr p j) h = SUCC q a g"
      "run (ll_load q) g = SUCC x b h'" "c=a+b"
    by (rule bind_succE[OF read[unfolded array_nth_def]])
  have ofs: "run (ll_ofs_ptr p j) (heap_of (heap_blocks h)) = SUCC q a g"
    by (simp only: heap_expand step)
  obtain k i xs where off: "p=element_ptr k i" "q=element_ptr k (i+sint j)"
    "in_heap (heap_blocks h) k xs" "0 \<le> i+sint j" "i+sint j \<le> int (length xs)"
    "a = cost ''ofs_ptr'' 1" "g = heap_of (heap_blocks h)"
    by (rule offset_step[OF ofs])
  note rd = load_step[OF step(2)[unfolded off(2,7)] off(3,4)]
  show thesis
    by (rule that[OF off(1,3,4) rd(1,2)])
       (simp only: rd(4) heap_expand, simp add: rd step(3) off(6) sum_credits_add sum_credits_single)
qed

lemma source_write:
  assumes wrun: "run (array_upd p j x) h = SUCC q c h'"
  obtains k i xs where "p=element_ptr k i" "in_heap (heap_blocks h) k xs"
    "0 \<le> i+sint j" "nat (i+sint j) < length xs"
    "heap_blocks h'=(heap_blocks h)[k:=Some (xs[nat (i+sint j):=llvm_val.the_val (to_val x)])]"
    "q=p" "charges c=2"
proof -
  obtain r a g b where step: "run (ll_ofs_ptr p j) h = SUCC r a g"
      "run (Monad.bind (ll_store x r) (\<lambda>_. Monad.return p)) g = SUCC q b h'" "c=a+b"
    by (rule bind_succE[OF wrun[unfolded array_upd_def]])
  have ofs: "run (ll_ofs_ptr p j) (heap_of (heap_blocks h)) = SUCC r a g"
    by (simp only: heap_expand step)
  obtain k i xs where off: "p=element_ptr k i" "r=element_ptr k (i+sint j)"
    "in_heap (heap_blocks h) k xs" "0 \<le> i+sint j" "i+sint j \<le> int (length xs)"
    "a = cost ''ofs_ptr'' 1" "g = heap_of (heap_blocks h)"
    by (rule offset_step[OF ofs])
  have wr: "run (ll_store x r) g = SUCC () b h'" "q=p"
    by (rule bind_succE[OF step(2)]; auto simp: run_simps)+
  note upd = store_step[OF wr(1)[unfolded off(2,7)] off(3,4)]
  show thesis
    by (rule that[OF off(1,3,4) upd(1) _ wr(2)])
       (simp_all add: upd step(3) off(6) sum_credits_add sum_credits_single)
qed

lemma source_new:
  fixes n :: "'w::len2 word"
  assumes ok: "run (narray_new TYPE('a::llvm_rep) n) h = SUCC p c h'"
  shows "charges c = 2 + unat n"
    "if n=0 then p=null \<and> h'=h else
       p=PTR (block_root (length (heap_blocks h))) \<and>
       heap_blocks h'=heap_blocks h @
           [Some (replicate (unat n) (llvm_val.the_val (to_val (init::'a))))]"
proof -
  obtain bs where h: "h=heap_of bs" by (metis heap_expand)
  have alloc: "run (ll_malloc TYPE('a) n) (heap_of bs) =
      SUCC (PTR (block_root (length bs))) (cost ''malloc'' (unat n))
        (heap_of (bs@[Some (replicate (unat n) (llvm_val.the_val (to_val (init::'a))))]))"
    if "n\<noteq>0" using that by (intro allocation_step) (simp add: unat_gt_0)
  show "charges c = 2 + unat n"
    "if n=0 then p=null \<and> h'=h else
       p=PTR (block_root (length (heap_blocks h))) \<and>
       heap_blocks h'=heap_blocks h @
           [Some (replicate (unat n) (llvm_val.the_val (to_val (init::'a))))]"
    using ok
    by (cases "n=0"; auto simp: h narray_new_def signed_nat_def array_new_def
       llvm_prim_arith_setup.ll_icmp_simps(1) from_bool_def llvm_prim_ctrl_setup.llc_if_simps
       run_bind basic_run_simps Monad.consume_def alloc sum_credits_add sum_credits_single)+
qed

lemma source_free:
  assumes ok: "run (narray_free p) h = SUCC u c h'"
  obtains (empty) "p=null" "h'=h" "charges c=2"
    | (live) k xs where "p=PTR (block_root k)" "in_heap (heap_blocks h) k xs"
       "heap_blocks h'=(heap_blocks h)[k:=None]" "charges c=3"
proof (cases "p=null")
  case True
  with ok show thesis
    by (auto simp: narray_free_def llvm_prim_arith_setup.ll_ptrcmp_simps(1)
      from_bool_def llvm_prim_ctrl_setup.llc_if_simps run_simps Monad.consume_def
      sum_credits_add sum_credits_single intro: empty)
next
  case False
  obtain d where free: "run (ll_free p) h = SUCC u d h'"
      "c=cost ''ptrcmp_eq'' 1 + (cost ''if'' 1 + d)"
    using ok False
    apply (simp add: narray_free_def llvm_prim_arith_setup.ll_ptrcmp_simps(1)
      from_bool_def llvm_prim_ctrl_setup.llc_if_simps run_bind basic_run_simps
      Monad.consume_def array_free_def)
    by (cases "run (ll_free p) h") (auto simp: add.assoc)
  have q: "run (ll_free p) (heap_of (heap_blocks h)) = SUCC u d h'"
    by (simp only: heap_expand free)
  show thesis
    apply (rule release_step[OF q])
    subgoal for k xs
      by (rule live[where k=k and xs=xs]) (simp_all add: free(2) sum_credits_add sum_credits_single)
    done
qed

end
