section \<open>Distributing the two groups and completing the local layout\<close>
theory Chain_Arrange_W
  imports "Mikan_Chain_Pack.Chain_Pack_W"
begin

hide_const (open) Correctness.cost

definition warrange :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wide_slots \<Rightarrow>
    wone_buffer \<Rightarrow> nat list option list \<Rightarrow> ((nat \<times> nat \<times> wide_slots) \<times> nat list option list,ecost) nrest" where
  "warrange TY Ps np d z mid buf bk = doN {
    ((nl,lefts),(nr,rights)) \<leftarrow> wsplit_local TY buf;
    (xs,bk) \<leftarrow> wwide_lists TY Ps np (nl,lefts) bk;
    (ys,bk) \<leftarrow> wwide_lists TY Ps np (nr,rights) bk;
    packed \<leftarrow> wchain_pack TY d nl nr z mid xs ys;
    RETURN (packed,bk) }"

sepref_register "warrange TYPE('l::len2)"
abbreviation "arranged_assn TY \<equiv> packed_slots_assn TY \<times>\<^sub>a bk_assn TY"

sepref_def warrange_impl is "uncurry6 (PR_CONST (warrange TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
      (wbcw TYPE('l))\<^sup>k *\<^sub>a (wide_slots_assn TYPE('l))\<^sup>d *\<^sub>a (wone_buffer_assn TYPE('l))\<^sup>d *\<^sub>a
      (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a arranged_assn TYPE('l)"
  unfolding PR_CONST_def warrange_def
  by sepref_solver

abbreviation "side_rows b us \<equiv> map cutab (side_filter b us)"
abbreviation "local_tables us d z ks os \<equiv>
    packed_result (length us + z) (chain_children d (side_rows True us) ks (side_rows False us))
      (chain_pieces (side_rows True us) os (side_rows False us))"

lemma side_lengths: "length (side_rows True us) + length (side_rows False us) = length us"
  by (induction us) auto

lemma side_prices:
  "sum_list (map rsize (side_rows True us)) + sum_list (map rsize (side_rows False us)) =
   sum_list (map rsize (map cutab us))"
  by (induction us) (auto simp: add_ac)

lemma buffer_canonical:
  assumes n: "k \<le> length cs" and live: "\<forall>q<length cs. (cs!q \<noteq> None) = (q<k)"
  shows "(k,cs) = cut_buffer (length cs) (map the (take k cs))"
proof -
  have e: "length (map the (take k cs)) = k" using n by simp
  have same: "cs = map Some (map the (take k cs)) @ replicate (length cs-k) None"
  proof (rule nth_equalityI)
    show "length cs = length (map Some (map the (take k cs)) @ replicate (length cs - k) None)"
      using n by (simp only: length_append length_map length_take; simp)
    fix i assume i: "i < length cs"
    show "cs!i = (map Some (map the (take k cs)) @ replicate (length cs-k) None)!i"
      using n i live[rule_format, OF i] by (cases "i<k"; cases "cs!i"; simp add: nth_append)
  qed
  show ?thesis by (simp only: e same[symmetric])
qed

abbreviation "arrange_charge n al \<equiv> 80*n + 3*al + 111"

theorem arrange_bound:
  assumes ps: "sorted_wrt (<) Ps" "set Ps \<subseteq> {..<N}" and init: "emptied N bk"
    and size: "length us \<le> length Ps" and good: "\<forall>v\<in>set (map cutab us). rgood (set Ps) v"
    and pay: "2*sum_list (map rsize (map cutab us)) \<le> al"
    and mid: "length ks=z+1" "length os=2*z+1" "z \<le> 2"
    and fit: "6*length Ps + 9 < max_snat LENGTH('l::len2)"
  shows "warrange TYPE('l) Ps (length Ps) d z (map Some (child_table ks),map Some (core_table z os))
     (cut_buffer (length Ps) us) (map Some bk) \<le> SPECT
     (emb (\<lambda>r. r = (local_tables us d z ks os,map Some bk))
       (lift_acost (arrange_charge (length Ps) al *m Kshape0)))"
proof -
  let ?l = "side_rows True us" and ?r = "side_rows False us"
  interpret H: chain_sizes ?l ?r ks os z by (unfold_locales, rule mid(1), rule mid(2))
  have n: "length us < max_snat LENGTH('l)" "3*(length us+z)+3 < max_snat LENGTH('l)"
    "length Ps + length Ps + 1 < max_snat LENGTH('l)" using size fit mid(3) by arith+
  have len: "length (side_filter b us) \<le> length us" for b by (rule length_filter_le)
  have valid: "\<forall>v\<in>set (side_rows b us). rgood (set Ps) v" for b using good by auto
  have room: "6*length (side_filter b us)+5 < max_snat LENGTH('l)" for b
     using len[of b] size fit by arith
  note dist = wwide_lists_bound[OF ps init len valid room n(3)]
  note pack = H.chain_pack_bound[unfolded side_lengths, OF n(2), unfolded length_map]
  have c: "cut_allowance (length Ps) ?l + cut_allowance (length Ps) ?r + 7*length us+3 +
         32*(length us+z+1) \<le> arrange_charge (length Ps) al"
    using cut_sum[OF valid, of True] cut_sum[OF valid, of False] side_prices[of us] side_lengths[of us] pay size mid(3)
    unfolding distrib_left by arith
  show ?thesis unfolding warrange_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF split_local_bound[OF n(1)]], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF dist], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF dist], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF pack], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    using c by linarith
qed

end
