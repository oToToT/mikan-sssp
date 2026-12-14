section \<open>Distance buckets and the minimum queue on words\<close>
theory Veb_Queue_W
  imports Veb_Operations_W Veb_Init_W
begin

subsection \<open>Cost of one queue operation\<close>

abbreviation "vqfits TY z C \<equiv>
  C < max_snat (len_of TY) \<and> 3*z < max_snat (len_of TY) \<and> 4 < max_snat (len_of TY)"

end
