section \<open>Paying for the end of the accepted block\<close>
theory Batch_Blocks
  imports "Mikan_Band.Band_Bill"
begin

text \<open>Charge a completed search to the core even if the accepted
  block ends well beyond the cut. The extra test can cause rejection
  only when the mass has already more than doubled. We use the dyadic
  phases from the start, including at high deficit.\<close>

definition capped_count :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "capped_count L G e = 2^e + e * (12*L div G)"

definition capped_pick where
  "capped_pick L T G s heavy n = Option.bind
    (List.find (\<lambda>k. heavy (s (4*G*Suc k)) \<or> capped_block L T G s k) [0..<n])
    (\<lambda>k. if heavy (s (4*G*Suc k)) then Some (Heavy_Block k)
      else map_option (Light_Cut k)
        (List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G]))"

end
