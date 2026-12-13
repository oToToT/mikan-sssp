section \<open>Transferring rows to recursive calls\<close>
theory Splice_Loop_W
  imports Splice_Order "Mikan_Deep_LLVM.Deep_Seek_W"
begin

type_synonym wwalk_state = "wfrontier \<times> seek_ws"
type_synonym wwalk_input = "nat list \<times> nat \<times> nat list \<times> nat \<times> wwalk_state"
type_synonym wwalk = "wwalk_input \<Rightarrow> (wwalk_state,ecost) nrest"
type_synonym wsplice_state = "nat \<times> wrows \<times> wwalk_state"

abbreviation "wwalk_state_assn TY \<equiv> wfrontier_assn TY \<times>\<^sub>a seek_ws_assn TY"
abbreviation "wwalk_input_assn TY \<equiv> vs_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a vs_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wwalk_state_assn TY"
abbreviation "wsplice_state_assn TY \<equiv> wbcw TY \<times>\<^sub>a wrows_assn TY \<times>\<^sub>a wwalk_state_assn TY"

definition wsplice_step :: "'l::len2 itself \<Rightarrow> wwalk \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wsplice_state
    \<Rightarrow> (wsplice_state,ecost) nrest" where
  "wsplice_step TY H depth i x = (case x of (j,(ks,os),buff,env) \<Rightarrow> doN {
     ((tag,xs),os) \<leftarrow> mop_oarray_extract os i;
     ASSERT (j+j < max_snat LENGTH('l));
     twice \<leftarrow> SPECc2 ''add'' (+) j j;
     leaf \<leftarrow> SPECc2 ''icmp_eq'' (=) twice i;
     MIf leaf
       (doN {
         ((vs,e),ks) \<leftarrow> mop_oarray_extract ks j;
         j \<leftarrow> wsuc TY j;
         result \<leftarrow> H (vs,e,xs,depth,buff,env);
         RETURN (j,(ks,os),result) })
       (doN {
         b \<leftarrow> wemit_band TY xs buff;
         RETURN (j,(ks,os),b,env) }) })"

definition wsplice_loop :: "'l::len2 itself \<Rightarrow> wwalk \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wrows \<Rightarrow> wwalk_state
    \<Rightarrow> (wwalk_state,ecost) nrest" where
  "wsplice_loop TY H depth no rows x = doN {
     (j,(ks,os),result) \<leftarrow> wfor TY 0 no (wsplice_step TY H depth) (0,rows,x);
     mop_oarray_free ks;
     mop_oarray_free os;
     RETURN result }"

context
  fixes H :: wwalk and HI
  assumes H_rule [sepref_fr_rules]:
    "(HI, PR_CONST H) \<in> (wwalk_input_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a wwalk_state_assn TYPE('l)"
begin

sepref_register "PR_CONST H" "wsplice_step TYPE('l::len2) H" "wsplice_loop TYPE('l::len2) H"

sepref_def wsplice_step_impl is "uncurry2 (PR_CONST (wsplice_step TYPE('l::len2) H))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wsplice_state_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wsplice_state_assn TYPE('l)"
  unfolding PR_CONST_def wsplice_step_def
  apply (subst PR_CONST_def[of H, symmetric])
  by sepref_solver

sepref_def wsplice_loop_impl is "uncurry3 (PR_CONST (wsplice_loop TYPE('l::len2) H))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wrows_assn TYPE('l))\<^sup>d *\<^sub>a (wwalk_state_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wwalk_state_assn TYPE('l)"
  unfolding PR_CONST_def wsplice_loop_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

end

definition Kwalk :: "(char list,nat) acost" where
  "Kwalk = Kexpand + Kemit + Kroute + mop_array_nth_cost + cost ''add'' 1 + cost ''sub'' 1 +
     cost ''icmp_eq'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1 + cost ''or'' 1 +
     cost ''if'' 1 + cost ''call'' 1 + for_it_cost + for_exit_cost"

lemma wfR2_Kwalk: "wfR2 Kwalk"
  unfolding Kwalk_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_Kexpand wfR2_Kemit wfR2_Kroute)

lemma walk_parts:
  "Kexpand \<le> Kwalk" "Kemit \<le> Kwalk" "Kroute \<le> Kwalk" "mop_array_nth_cost \<le> Kwalk"
  "cost ''add'' 1 \<le> Kwalk" "cost ''sub'' 1 \<le> Kwalk" "cost ''icmp_eq'' 1 \<le> Kwalk"
  "cost ''icmp_slt'' 1 \<le> Kwalk" "cost ''and'' 1 \<le> Kwalk" "cost ''or'' 1 \<le> Kwalk"
  "cost ''if'' 1 \<le> Kwalk" "cost ''call'' 1 \<le> Kwalk" "for_it_cost \<le> Kwalk" "for_exit_cost \<le> Kwalk"
  unfolding Kwalk_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition unread where
  "unread i xs = replicate i None @ drop i (map Some xs)"

lemma next_read:
  assumes i: "i < length xs"
  shows "mop_oarray_extract (unread i xs) i \<le>
    SPECT (emb (\<lambda>r. r = (xs!i, unread (Suc i) xs)) (lift_acost (1 *m Kwalk)))"
proof -
  have j: "i < length (map Some xs)" using i by simp
  have at: "i < length (unread i xs)" "unread i xs ! i \<noteq> None" "the (unread i xs ! i) = xs!i"
    using rnone_step[OF j] j i unfolding unread_def by simp_all
  have eq: "(unread i xs)[i:=None] = unread (Suc i) xs" unfolding unread_def by (rule rnone_step(3)[OF j])
  show ?thesis by (rule extract_K[OF at(1,2) walk_parts(4), unfolded at(3) eq])
qed

abbreviation "read_kids ts \<equiv> ordered_kids (action_keys ts)"
abbreviation "read_sets ts \<equiv> ordered_outer (map action_set ts)"
abbreviation "kid_index ts i \<equiv> length (action_keys (take i ts))"

lemma read_outer:
  assumes i: "i < length ts"
  shows "mop_oarray_extract (unread i (read_sets ts)) i \<le>
    SPECT (emb (\<lambda>r. r = ((0,sorted_list_of_set (action_set (ts!i))), unread (Suc i) (read_sets ts)))
      (lift_acost (1 *m Kwalk)))"
proof -
  have ix: "i < length (read_sets ts)" using i by simp
  have eq: "read_sets ts ! i = (0,sorted_list_of_set (action_set (ts!i)))" using i by simp
  show ?thesis by (rule next_read[OF ix, unfolded eq])
qed

lemma read_child:
  assumes i: "i < length ts" and t: "ts!i = Descend P e A"
  defines "j \<equiv> kid_index ts i"
  shows "mop_oarray_extract (unread j (read_kids ts)) j \<le>
    SPECT (emb (\<lambda>r. r = ((sorted_list_of_set P,e), unread (Suc j) (read_kids ts))) (lift_acost (1 *m Kwalk)))"
proof -
  have cut: "take i ts @ (ts!i # drop (Suc i) ts) = ts" by (simp only: Cons_nth_drop_Suc[OF i] append_take_drop_id)
  have eq: "action_keys ts = action_keys (take i ts) @ (P,e) # action_keys (drop (Suc i) ts)"
    using arg_cong[OF cut, of "\<lambda>us. action_keys us"] by (simp add: t)
  have len: "j < length (read_kids ts)" by (subst eq) (simp add: j_def)
  have kid: "read_kids ts ! j = (sorted_list_of_set P,e)" by (subst eq) (simp add: j_def nth_append)
  show ?thesis by (rule next_read[OF len, unfolded kid])
qed

end
