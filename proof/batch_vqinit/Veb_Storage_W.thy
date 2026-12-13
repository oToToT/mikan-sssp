section \<open>Array storage for the ball queue\<close>
theory Veb_Storage_W
  imports "Mikan_Batch_Vword.Veb_Address_W" "Mikan_Batch_Vqueue.Veb_Queue"
begin

abbreviation "vq_assn T \<equiv> wgs_nat T \<times>\<^sub>a wgs_nat T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a array_assn (wpair_assn T)"

end
