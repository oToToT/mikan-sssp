section \<open>Recursive updates of the integer set\<close>
theory Veb_Rec_W
  imports "Mikan_Batch_Vword.Veb_Key_W" "Mikan_Batch_Vword.Veb_Alone_W"
begin

text \<open>The executable procedures take no fuel argument. At most
one of the two substructures needs a recursive operation. The last
store replaces the minimum after control returns to the parent.\<close>

type_synonym wvput_input = "nat \<times> nat \<times> nat \<times> nat \<times> nat list"
type_synonym wvput_fun = "wvput_input \<Rightarrow> (nat list,ecost) nrest"

definition wvput_body :: "'l::len2 itself \<Rightarrow> wvput_fun \<Rightarrow> wvput_fun" where
  "wvput_body TY rec arg = (case arg of (z,p,w,x,a) \<Rightarrow> doN {
     m \<leftarrow> mop_array_nth a p;
     one \<leftarrow> SPECc2 ''icmp_eq'' (=) w 1;
     empty \<leftarrow> SPECc2 ''icmp_eq'' (=) m z;
     stop \<leftarrow> SPECc2 ''or'' (\<or>) one empty;
     MIf stop (doN {
       r \<leftarrow> wveb_slot TY p w x;
       mop_array_upd a r x }) (doN {
       (h,y) \<leftarrow> wveb_order TY x m;
       (lo,hi) \<leftarrow> wveb_bits TY w;
       (i,j) \<leftarrow> wveb_parts TY lo y;
       q \<leftarrow> wveb_child TY p hi lo i;
       c \<leftarrow> wveb_first TY z q lo a;
       fresh \<leftarrow> SPECc2 ''icmp_eq'' (=) c z;
       a \<leftarrow> MIf fresh (doN {
         r \<leftarrow> wveb_slot TY q lo j;
         b \<leftarrow> mop_array_upd a r j;
         ASSERT (p+1 < max_snat LENGTH('l));
         s \<leftarrow> SPECc2 ''add'' (+) p 1;
         rec (z,s,hi,i,b) }) (rec (z,q,lo,j,a));
       mop_array_upd a p h }) })"

definition wvput :: "'l::len2 itself \<Rightarrow> wvput_fun" where
  "wvput TY = RECT' (wvput_body TY)"

lemma wvput_mono: "mono2 (wvput_body TYPE('l::len2))"
  unfolding wvput_body_def case_prod_unfold by refine_mono

lemma wvput_unfold:
  "wvput TYPE('l::len2) arg = consume (wvput_body TYPE('l) (wvput TYPE('l)) arg) (cost ''call'' 1)"
  unfolding wvput_def by (rule RECT'_unfold[OF wvput_mono])

abbreviation "wvput_assn T \<equiv> snat_assn' T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a wgs_nat T"

sepref_register "wvput TYPE('l::len2)"
sepref_def wvput_impl is "PR_CONST (wvput TYPE('l::len2))"
  :: "(wvput_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wgs_nat TYPE('l)"
  unfolding PR_CONST_def wvput_def wvput_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

type_synonym wvdel_input = "nat \<times> nat \<times> nat \<times> nat list"
type_synonym wvdel_fun = "wvdel_input \<Rightarrow> (nat list,ecost) nrest"

definition wvdel_body :: "'l::len2 itself \<Rightarrow> wvdel_fun \<Rightarrow> wvdel_fun" where
  "wvdel_body TY rec arg = (case arg of (z,p,w,a) \<Rightarrow> doN {
     one \<leftarrow> SPECc2 ''icmp_eq'' (=) w 1;
     MIf one (doN {
       x \<leftarrow> wveb_first TY z p w a;
       r \<leftarrow> wveb_slot TY p w x;
       mop_array_upd a r z }) (doN {
       (lo,hi) \<leftarrow> wveb_bits TY w;
       ASSERT (p+1 < max_snat LENGTH('l));
       s \<leftarrow> SPECc2 ''add'' (+) p 1;
       i \<leftarrow> wveb_first TY z s hi a;
       empty \<leftarrow> SPECc2 ''icmp_eq'' (=) i z;
       MIf empty (mop_array_upd a p z) (doN {
         q \<leftarrow> wveb_child TY p hi lo i;
         j \<leftarrow> wveb_first TY z q lo a;
         last \<leftarrow> wveb_alone TY z q lo j a;
         d \<leftarrow> wpub_pow2 TY lo;
         ASSERT (i*d < max_snat LENGTH('l) \<and> i*d+j < max_snat LENGTH('l));
         t \<leftarrow> SPECc2 ''mul'' (*) i d;
         h \<leftarrow> SPECc2 ''add'' (+) t j;
         a \<leftarrow> MIf last (doN {
           r \<leftarrow> wveb_slot TY q lo j;
           b \<leftarrow> mop_array_upd a r z;
           rec (z,s,hi,b) }) (rec (z,q,lo,a));
         mop_array_upd a p h }) }) })"

definition wvdel :: "'l::len2 itself \<Rightarrow> wvdel_fun" where
  "wvdel TY = RECT' (wvdel_body TY)"

lemma wvdel_mono: "mono2 (wvdel_body TYPE('l::len2))"
  unfolding wvdel_body_def case_prod_unfold by refine_mono

lemma wvdel_unfold:
  "wvdel TYPE('l::len2) arg = consume (wvdel_body TYPE('l) (wvdel TYPE('l)) arg) (cost ''call'' 1)"
  unfolding wvdel_def by (rule RECT'_unfold[OF wvdel_mono])

abbreviation "wvdel_assn T \<equiv> snat_assn' T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a wgs_nat T"

sepref_register "wvdel TYPE('l::len2)"
sepref_def wvdel_impl is "PR_CONST (wvdel TYPE('l::len2))"
  :: "(wvdel_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wgs_nat TYPE('l)"
  unfolding PR_CONST_def wvdel_def wvdel_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

end
