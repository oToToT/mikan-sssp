section \<open>Choosing a direction and retaining the visible records\<close>
theory Batch_Trace
  imports Batch_CSR
begin

type_synonym batch_indicator = "(band_choice \<times> nat) option"

text \<open>None at the outer level means retry. At the inner level it
  means that both directions are heavy. A Boolean answer selects the
  stored records of a light direction. Ties go to the out-search.\<close>

fun light_block :: "band_choice \<Rightarrow> bool" where
  "light_block (Heavy_Block _) = False"
| "light_block (Light_Cut _ _) = True"

fun batch_vote :: "batch_indicator \<Rightarrow> batch_indicator \<Rightarrow> bool option option" where
  "batch_vote None None = None"
| "batch_vote (Some (x,p)) None = (if light_block x then Some (Some True) else None)"
| "batch_vote None (Some (y,q)) = (if light_block y then Some (Some False) else None)"
| "batch_vote (Some (x,p)) (Some (y,q)) =
    Some (if light_block x \<and> (\<not>light_block y \<or> p \<le> q) then Some True
      else if light_block y then Some False else None)"

definition needed :: "band_choice \<Rightarrow> nat \<Rightarrow> band_choice \<Rightarrow> nat \<Rightarrow> nat" where
  "needed x p y q = (if light_block x then if light_block y then min p q else p
                     else if light_block y then q else max p q)"

definition selected :: "band_choice \<Rightarrow> nat \<Rightarrow> band_choice \<Rightarrow> nat \<Rightarrow> bool option" where
  "selected x p y q = (if light_block x \<and> (\<not>light_block y \<or> p \<le> q) then Some True
                       else if light_block y then Some False else None)"

lemma batch_vote_at:
  "batch_vote (if p \<le> b then Some (x,p) else None) (if q \<le> b then Some (y,q) else None)
   = (if needed x p y q \<le> b then Some (selected x p y q) else None)"
  unfolding needed_def selected_def by (auto split: if_splits)

lemma needed_between:
  assumes "a \<le> p" "a \<le> q" "p \<le> T" "q \<le> T"
  shows "a \<le> needed x p y q" "needed x p y q \<le> T"
  using assms unfolding needed_def by (auto simp: min_def max_def)

lemma selected_first:
  fixes f g :: "nat \<Rightarrow> 'a"
  assumes a: "a = (case x of Heavy_Block k \<Rightarrow> None | Light_Cut k i \<Rightarrow> Some (f i,p))"
    and b: "b = (case y of Heavy_Block k \<Rightarrow> None | Light_Cut k i \<Rightarrow> Some (g i,q))"
  shows "case selected x p y q of None \<Rightarrow> first_light a b = None
       | Some out \<Rightarrow> (\<exists>z. first_light a b = Some z \<and> (if out then a else b) = Some (z,needed x p y q))"
  unfolding a b selected_def needed_def by (cases x; cases y; auto simp: min_def)

lemma light_selected:
  assumes w: "selected x p y q = Some out"
  shows "(if out then p else q) = needed x p y q"
    "light_block (if out then x else y)"
  using w unfolding selected_def needed_def by (cases "light_block x"; cases "light_block y"; auto simp: min_def split: if_splits)+

definition live_records :: "bool list \<Rightarrow> helem list \<Rightarrow> helem list" where
  "live_records a ps = filter (\<lambda>p. a ! snd p) ps"

lemma sum_list_filter_le_nat: "sum_list (map (f :: 'a \<Rightarrow> nat) (filter P xs)) \<le> sum_list (map f xs)"
  by (induction xs) auto

lemma live_records_bounds:
  "length (live_records a ps) \<le> length ps"
  "vol_pts mass (live_records a ps) \<le> vol_pts mass ps"
  "mag (live_records a ps) \<le> mag ps"
  unfolding live_records_def vol_pts_def by (auto intro: length_filter_le mag_filter_le sum_list_filter_le_nat)

definition twide_filter :: "bool list \<Rightarrow> helem list \<Rightarrow> helem list tick" where
  "twide_filter a ps = do {
    _ \<leftarrow> step 1 ();
    tfilter 2 (\<lambda>p. a ! snd p) ps }"

lemma twide_filter_eq:
  "twide_filter a ps = step (3 * length ps + 2) (live_records a ps)"
  by (simp add: twide_filter_def tfilter_eq step_pad live_records_def)

lemma live_prefix:
  assumes order: "sorted (map fst ps)" and verts: "set (map snd ps) \<subseteq> {..<N}"
    and mark: "U = {v. v<N \<and> ua!v}"
  shows "prefix_ball (live_records ua ps) r = U \<inter> prefix_ball ps r"
proof -
  have h: "sorted (map fst (live_records ua ps))" unfolding live_records_def by (rule sorted_filter[OF order])
  have le: "v < N" if "(d,v) \<in> set ps" for d v using that verts by force
  show ?thesis unfolding prefix_ball_def set_map sorted_upto[OF h] sorted_upto[OF order]
    unfolding live_records_def mark
    by (auto dest: le)
qed

definition seed_trace where
  "seed_trace N ua U read_mass limit D balls vol (b::nat) ps \<longleftrightarrow>
    distinct (map snd ps) \<and> sorted (map fst ps) \<and> set (map snd ps) \<subseteq> {..<N} \<and>
    length ps \<le> limit \<and> vol_pts read_mass ps \<le> limit \<and>
    distinct (map snd (live_records ua ps)) \<and> sorted (map fst (live_records ua ps)) \<and>
    set (map snd (live_records ua ps)) \<subseteq> U \<and>
    (\<forall>j\<le>2*D. vol (balls j) \<le> b \<longrightarrow> prefix_ball (live_records ua ps) j = balls j)"

definition batch_slices :: "helem list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> rside" where
  "batch_slices ps r q g = RLight (cnt ps r) (cnt ps q) (cnt ps (r-g)) (cnt ps (r+g))"

lemma slice_sets:
  assumes g: "g \<le> r"
  shows "rabs ps (batch_slices ps r q g) =
    Side_Light (prefix_ball ps r) (prefix_ball ps q) (prefix_band ps r g)"
  unfolding rabs_def batch_slices_def prefix_band_def if_P[OF g] prefix_ball_cnt by simp

text \<open>The rank already supplies the index of the winning shell.
  Read the four boundaries directly instead of looking for a block
  again. Each scan starts at zero, so ties at the boundary are included
  even if a shell or the peel has zero width.\<close>

definition tbatch_slices :: "nat list \<Rightarrow> helem list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> rside tick" where
  "tbatch_slices mass ps D den i g = do {
     r \<leftarrow> step 1 (D*i div den);
     j \<leftarrow> step 1 (i+1);
     q \<leftarrow> step 1 (D*j div den);
     lo \<leftarrow> step 1 (r-g);
     hi \<leftarrow> step 1 (r+g);
     a \<leftarrow> adv mass ps r (0,0);
     d \<leftarrow> adv mass ps q (0,0);
     l \<leftarrow> adv mass ps lo (0,0);
     h \<leftarrow> adv mass ps hi (0,0);
     tret (RLight (fst a) (fst d) (fst l) (fst h)) }"

lemma tbatch_slices_val:
  "tval (tbatch_slices mass ps D den i g) = batch_slices ps (grid D den i) (grid D den (Suc i)) g"
  by (simp add: tbatch_slices_def batch_slices_def grid_def adv0(1))

lemma tbatch_slices_time:
  "ttime (tbatch_slices mass ps D den i g) \<le> 24*length ps+17"
proof -
  have h: "ttime (adv mass ps r (0,0)) \<le> 6*length ps+3" for r
    by (rule order_trans[OF adv0(2)]) (intro add_le_mono mult_le_mono2 cnt_le order_refl)
  show ?thesis unfolding tbatch_slices_def tick_simps
    using h[of "D*i div den"] h[of "D*(i+1) div den"] h[of "D*i div den-g"] h[of "D*i div den+g"] by arith
qed

definition tbatch_live where
  "tbatch_live ua mass ps D den i g = do {
     kept \<leftarrow> twide_filter ua ps;
     z \<leftarrow> tbatch_slices mass kept D den i g;
     tret (kept,z) }"

lemma tbatch_live_val:
  "tval (tbatch_live ua mass ps D den i g) =
    (live_records ua ps,batch_slices (live_records ua ps) (grid D den i) (grid D den (Suc i)) g)"
  by (simp only: tbatch_live_def twide_filter_eq tick_simps tbatch_slices_val)

lemma tbatch_live_time:
  "ttime (tbatch_live ua mass ps D den i g) \<le> 27*length ps+19"
  using tbatch_slices_time[of mass "live_records ua ps" D den i g] live_records_bounds(1)[of ua ps]
  unfolding tbatch_live_def twide_filter_eq tick_simps by arith

ML_val \<open>
  val _ = RAM_Audit.check @{context} @{const_name tbatch_live};
  val _ = if null (Thm_Deps.all_oracles @{thms tbatch_live_val tbatch_live_time})
    then () else error "Unexpected oracle in the counted trace reader";
\<close>

context band_csr
begin

definition thin_trace where
  "thin_trace U S out ps \<longleftrightarrow> distinct (map snd ps) \<and> set (map snd ps) \<subseteq> U \<and>
    (\<forall>i\<le>2*D. prefix_ball ps i = set_ball U S out i)"

end

subsection \<open>Deciding a trial from two completed-block reports\<close>

type_synonym seed_params = "nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat"

abbreviation seed_params_assn :: "'l::len2 itself \<Rightarrow> seed_params \<Rightarrow> _ \<Rightarrow> assn" where
  "seed_params_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a
     snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

type_synonym wseed_record = "wbatch_answer \<times> (nat \<times> nat) list"
abbreviation "wseed_record_assn TY \<equiv> wbatch_answer_assn TY \<times>\<^sub>a bkt_assn TY"

definition wbudget :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wbudget TY b T = doN {
    ASSERT (b + b < max_snat LENGTH('l));
    z \<leftarrow> SPECc2 ''add'' (+) b b;
    le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) z T;
    MIf le (RETURN z) (RETURN T) }"

sepref_register "wbudget TYPE('l::len2)"

sepref_def wbudget_impl is "uncurry (PR_CONST (wbudget TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wbudget_def by sepref

type_synonym wvote = "bool \<times> bool \<times> bool"

definition vote_abs :: "wvote \<Rightarrow> bool option option" where
  "vote_abs r = (case r of (retry,both,out) \<Rightarrow> if retry then None else Some (if both then None else Some out))"

definition wbatch_vote :: "wbatch_answer \<Rightarrow> wbatch_answer \<Rightarrow> (wvote,ecost) nrest" where
  "wbatch_vote x y = (case x of (cx,hx,k,i,p) \<Rightarrow> case y of (cy,hy,l,j,q) \<Rightarrow> doN {
     ax \<leftarrow> SPECc2 ''or'' (\<or>) cx hx;
     ay \<leftarrow> SPECc2 ''or'' (\<or>) cy hy;
     both \<leftarrow> SPECc2 ''and'' (\<and>) ax ay;
     more \<leftarrow> SPECc2 ''or'' (\<or>) cx cy;
     retry \<leftarrow> SPECc2 ''and'' (\<and>) both more;
     cheaper \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) p q;
     prefer \<leftarrow> SPECc2 ''or'' (\<or>) ay cheaper;
     light \<leftarrow> SPECc1 ''add'' Not ax;
     out \<leftarrow> SPECc2 ''and'' (\<and>) light prefer;
     RETURN (retry,both,out) })"

abbreviation "vote_assn \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"

sepref_register wbatch_vote

sepref_def wbatch_vote_impl is "uncurry wbatch_vote"
  :: "(wbatch_answer_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wbatch_answer_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a vote_assn"
  unfolding wbatch_vote_def by sepref

definition Kvote :: "(char list,nat) acost" where
  "Kvote = cost ''or'' 1 + cost ''and'' 1 + cost ''icmp_sle'' 1 + cost ''add'' 1"

lemma wfR2_Kvote: "wfR2 Kvote" unfolding Kvote_def by simp

lemma vote_logic:
  "vote_abs (((cx \<or> hx) \<and> (cy \<or> hy)) \<and> (cx \<or> cy),
     (cx \<or> hx) \<and> (cy \<or> hy), \<not>(cx \<or> hx) \<and> ((cy \<or> hy) \<or> p \<le> q)) =
    batch_vote (batch_rank_abs (cx,hx,k,i,p)) (batch_rank_abs (cy,hy,l,j,q))"
  by (cases cx; cases cy; cases hx; cases hy; simp add: vote_abs_def batch_rank_abs_def)

lemma wbatch_vote_spec:
  "wbatch_vote x y \<le> SPECT (emb (\<lambda>r. vote_abs r = batch_vote (batch_rank_abs x) (batch_rank_abs y))
       (lift_acost (9 *m Kvote)))"
proof -
  have K: "cost ''or'' 1 \<le> Kvote" "cost ''and'' 1 \<le> Kvote" "cost ''icmp_sle'' 1 \<le> Kvote" "cost ''add'' 1 \<le> Kvote"
    unfolding Kvote_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have neg: "SPECc1 ''add'' Not v \<le> SPECT (emb (\<lambda>x. x = (\<not>v)) (lift_acost (1 *m Kvote)))" for v
    by (rule spec_oneK[OF _ K(4)]) (auto simp: SPECc1_def le_fun_def emb'_def lift_acost_cost one_enat_def)
  have time: "(9::nat) = 1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))" by simp
  obtain cx hx k i p where x: "x = (cx,hx,k,i,p)" by (cases x) auto
  obtain cy hy l j q where y: "y = (cy,hy,l,j,q)" by (cases y) auto
  show ?thesis unfolding x y time wbatch_vote_def prod.case
    apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)+
    apply (rule spec_bindK[OF specc2_K[OF K(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)
    apply (rule spec_bindK[OF neg], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(2)]], hypsubst)
    by (rule spec_retK, rule vote_logic)
qed

lemmas wbatch_vote_llvm = llvm_costed_refinement[OF wbatch_vote_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wbatch_vote_spec]

end
