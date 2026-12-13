section \<open>Machine bounds shared by the local trials\<close>
theory Local_Grid_W
  imports Veb_Local_W "Mikan_Batch_Grids.Capped_Geometry"
begin

locale local_grid_ram = band_ram V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm
  for V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm +
  fixes TY :: "'l::len2 itself" and H m :: nat
  assumes mass_len: "length mass = N" and depth: "bits N \<le> L"
    and bounds: "bconst H" "m \<le> H" "\<And>dir. length (to dir) \<le> m"
    and word: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l)" "24*L < max_snat LENGTH('l)"
    and grid: "4 * Gr.G0 * Suc Gr.N0 \<le> H" "D * (4 * Gr.G0 * Suc Gr.N0) + cap_peel \<le> H"
    and table: "Tm < length btab"
begin

lemma local_read_bounds:
  assumes P: "P \<subseteq> V" and bud: "bud \<le> G.vol P"
    and len: "length pts \<le> bud" and vol: "vol_pts mass (map hrec pts) \<le> bud"
  shows "rreader.rconst mass (map hrec pts) (G.vol P) Gr.G0 Gr.N0 D cap_peel H"
    "G.vol P < length btab" "x \<le> G.vol P \<Longrightarrow> btab!x = bits x"
proof -
  have tot: "G.vol P \<le> Tm" by (rule order_trans[OF G.vol_mono[OF P subset_refl] Tm])
  interpret R: rreader mass "map hrec pts" btab L "G.vol P" Gr.G0 Gr.N0 D cap_shells cap_peel
    by unfold_locales (rule btab, use tot in arith)
  have H: "Suc (G.vol P) \<le> H" by (rule bconst_TB[OF bounds(1) tot])
  have "1 * Suc Gr.N0 \<le> 4 * Gr.G0 * Suc Gr.N0" by (rule mult_le_mono1) simp
  then have count: "Gr.N0 \<le> H" using grid(1) by (simp only: mult_1; arith)
  have Psize: "G.vol P \<le> H" using H by arith
  note bound = order_trans[OF bud Psize]
  show "rreader.rconst mass (map hrec pts) (G.vol P) Gr.G0 Gr.N0 D cap_peel H"
    unfolding R.rconst_def length_map
    by (intro conjI order_trans[OF len bound] order_trans[OF vol bound] grid Psize count)
  show "G.vol P < length btab" using tot table by arith
  show "x \<le> G.vol P \<Longrightarrow> btab!x = bits x" by (rule btab) (use tot in arith)
qed

end

end
