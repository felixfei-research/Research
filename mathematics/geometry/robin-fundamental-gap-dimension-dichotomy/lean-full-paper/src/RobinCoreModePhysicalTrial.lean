import RobinCorePhysicalMode
import RobinClampedModeDerivatives
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1400000
def physicalCoreTrial (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) (g:ℝ→ℝ) :=
  clampedModeTrial (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ) (physicalCoreFrequency K β) (physicalCoreMidline K) g
theorem physical_core_trial_value (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) {g:ℝ→ℝ}
    (hSupp:∀ x∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ),g x=0)
    {x y:ℝ} (hx:x∈Ioo (0:ℝ) 1) (hy:y∈Icc (K.floor x) (K.roof x)) :
    physicalCoreTrial K β hβ g (planeCart x y)=g x*sliceShiftMode (K.floor x) (K.roof x) β y := by
  by_cases hX:x∈Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)
  · have hp:planeCart x y∈K.carrier:=by
      have H:=K.verticalSection_eq_Icc (Ioo_subset_Icc_self hx)
      change y∈K.verticalSection x
      rw [H];exact hy
    have hY:|y| ≤1:=by
      have H:=aligned_vertical_abs_le_thickness K hp
      rw [planeCart_y] at H
      exact H.trans (aligned_thickness_le_one K)
    have hY':y∈Icc (-1:ℝ) 1:=abs_le.mp hY
    unfold physicalCoreTrial
    rw [clamped_mode_eval hX hY',core_physical_frequency_formula K β hx]
    unfold physicalCoreMidline sliceShiftMode sliceCenter sliceCosMode; rw [add_comm (K.floor x) (K.roof x)]
  · simp [physicalCoreTrial,clampedModeTrial,planeCart_x,hSupp _ hX]
theorem physical_core_trial_lipschitz (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β)
    {g:ℝ→ℝ} {Lg:ℝ≥0} (hg:LipschitzWith Lg g) {G:ℝ} (hG:0≤G) (hgb:∀ x,|g x| ≤G) :
    ∃ L:ℝ≥0,LipschitzWith L (physicalCoreTrial K β hβ g) := by
  have hr:=aligned_localization_radius_pos K hβ
  have he:0<alignedThickness K:=(aligned_thickness_spec K).2.1
  have hI:corePhysicalLeft K β hβ≤corePhysicalRight K β hβ:=by
    unfold corePhysicalLeft corePhysicalRight localizedAxial;linarith
  have hK (x:ℝ) (hx:x∈Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) :
      |physicalCoreFrequency K β x| ≤2*π/alignedThickness K := by
    have H:=moving_frequency_abs (mul_pos hβ he) (core_physical_width_bound K hβ hLarge hx).1
    unfold physicalCoreFrequency
    rw [abs_div,abs_of_pos he,abs_of_nonneg H.1]
    exact div_le_div_of_nonneg_right H.2 he.le
  have hC (x:ℝ) (hx:x∈Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) :
      |physicalCoreMidline K x| ≤alignedThickness K := by
    have hx':x∈Ioo (0:ℝ) 1:=by
      have H:=core_physical_interval_trim K hβ hx
      exact ⟨by linarith [H.1],by linarith [H.2]⟩
    have hZ:=Ioo_subset_Icc_self hx'
    have hR:=aligned_vertical_abs_le_thickness K (K.roof_mem hZ)
    have hF:=aligned_vertical_abs_le_thickness K (K.floor_mem hZ)
    rw [planeCart_y] at hR hF
    unfold physicalCoreMidline
    rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
    exact (div_le_iff₀ (by norm_num : 0<(2:ℝ))).mpr ((abs_add_le _ _).trans (by linarith))
  exact clamped_mode_trial_lipschitz hI (core_physical_frequency_lip K hβ hLarge) (core_physical_midline_lip K hβ) hg
    (show 0≤2*π/alignedThickness K by positivity) he.le hG hK hC hgb
theorem physical_core_trial_H1 (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β)
    {g:ℝ→ℝ} {Lg:ℝ≥0} (hg:LipschitzWith Lg g) {G:ℝ} (hG:0≤G) (hgb:∀ x,|g x| ≤G) :
    ∃ u:H1 (alignedRobinRegion K),
      (H1Mass (alignedRobinRegion K) u:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] physicalCoreTrial K β hβ g ∧
      (H1Trace (alignedRobinCentered K) u:Point 2→ℝ)=ᵐ[surfaceMeasure (alignedRobinCentered K)] physicalCoreTrial K β hβ g ∧
      ∀ i:Fin 2,(partialMap (alignedRobinRegion K).carrier i u.val:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier]
        fun z=>lineDeriv ℝ (physicalCoreTrial K β hβ g) z (EuclideanSpace.single i 1) := by
  obtain ⟨L,hL⟩:=physical_core_trial_lipschitz K hβ hLarge hg hG hgb
  obtain ⟨u,hMass,hPart⟩:=lipschitz_physical_H1 (alignedRobinRegion K) hL
  exact ⟨u,hMass,lipschitz_physical_trace (alignedRobinCentered K) hL u hMass,hPart⟩
#print axioms physical_core_trial_value
#print axioms physical_core_trial_lipschitz
#print axioms physical_core_trial_H1
end RobinFull
