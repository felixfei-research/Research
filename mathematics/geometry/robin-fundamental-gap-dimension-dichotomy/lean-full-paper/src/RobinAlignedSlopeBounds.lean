import RobinAlignedThickness
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
theorem aligned_roof_floor_trim_lip (K : DiameterAlignedBody) {a : ℝ} (ha : 0<a) :
    LipschitzOnWith (alignedThickness K/a).toNNReal K.roof (Icc a (1-a)) ∧
      LipschitzOnWith (alignedThickness K/a).toNNReal K.floor (Icc a (1-a)) := by
  obtain ⟨q,hq,hW,hWmax,hpos,hR,hF⟩:=K.width_trimmed_positive_and_lip a ha
  have hE : K.width q=alignedThickness K := le_antisymm ((aligned_thickness_spec K).2.2 q hq)
    (hWmax _ ⟨(aligned_thickness_spec K).1.1.le,(aligned_thickness_spec K).1.2.le⟩)
  rw [hE] at hR hF
  refine ⟨hR,?_⟩
  have H : LipschitzOnWith (alignedThickness K/a).toNNReal (fun x=> -(-K.floor x)) (Icc a (1-a)):=hF.neg
  simpa only [neg_neg] using H
theorem aligned_roof_floor_slope_bound (K : DiameterAlignedBody) {a x : ℝ} (ha : 0<a) (hx : x∈Ioo a (1-a)) :
    |deriv K.roof x|≤alignedThickness K/a ∧ |deriv K.floor x|≤alignedThickness K/a := by
  have hL:=aligned_roof_floor_trim_lip K ha
  have hn : Icc a (1-a)∈𝓝 x:=mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
  have hB : 0≤alignedThickness K/a:=div_nonneg (aligned_thickness_spec K).2.1.le ha.le
  have H (f : ℝ→ℝ) (h : LipschitzOnWith (alignedThickness K/a).toNNReal f (Icc a (1-a))) :
      |deriv f x|≤alignedThickness K/a := by
    by_cases hD : DifferentiableAt ℝ f x
    · have H:=hD.hasDerivAt.le_of_lipschitzOn hn h
      simpa [Real.norm_eq_abs,Real.coe_toNNReal _ hB] using H
    · rw [deriv_zero_of_not_differentiableAt hD,abs_zero]
      exact hB
  exact ⟨H _ hL.1,H _ hL.2⟩
#print axioms aligned_roof_floor_trim_lip
#print axioms aligned_roof_floor_slope_bound
end RobinFull
