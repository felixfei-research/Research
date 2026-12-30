import ASEPGenericScaledEndpointL1
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
theorem asepGenericRealFloorDiffusiveScale :
    Tendsto (fun r:ℝ=>((⌊r⌋₊:ℝ)/r)) atTop (𝓝 1)∧
    Tendsto (fun r:ℝ=>1-((⌊r⌋₊:ℝ)/r)^2) atTop (𝓝 0)∧
    Tendsto (fun r:ℝ=>((⌊r⌋₊:ℝ)/r-1)^2) atTop (𝓝 0):=by
  have h:Tendsto (fun r:ℝ=>1-(⌊r⌋₊:ℝ)/r) atTop (𝓝 0):=by
    apply squeeze_zero' _ _ (tendsto_inv_atTop_zero: Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact sub_nonneg.mpr ((div_le_one hr).mpr (Nat.floor_le hr.le))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      have hh:=Nat.lt_floor_add_one r
      have hle:(r-(⌊r⌋₊:ℝ))/r≤1/r:=(div_le_div_iff_of_pos_right hr).mpr (by linarith)
      convert hle using 1 <;> field_simp
  have h1:Tendsto (fun r:ℝ=>(⌊r⌋₊:ℝ)/r) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub h
  exact ⟨h1,by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (h1.pow 2),by simpa using (h1.sub_const 1).pow 2⟩
#print axioms asepGenericRealFloorDiffusiveScale
end
end ASEPTwoPin
