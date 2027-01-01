import RobinPotentialLocalization
import RobinPotentialLongSide
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1300000
def alignedLocalizationRadius (K : DiameterAlignedBody) (β : ℝ) :=
    potentialRadius (alignedPotential K β) (alignedMaxWidthPoint K)
theorem aligned_potential_continuousAt (K : DiameterAlignedBody) {β x : ℝ} (hβ : 0<β) (hx : x∈Ioo (0:ℝ) 1) :
    ContinuousAt (alignedPotential K β) x := by
  have hC : ContinuousAt K.width x:=(K.roof_continuousAt_central hx).sub (K.floor_continuousAt_central hx)
  have hP : 0<K.width x:=sub_pos.mpr (aligned_width_positive K hx)
  exact ((slice_unit_mu_deriv hβ hP).continuousAt.comp hC).sub continuousAt_const
theorem aligned_localization_radius_pos (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) :
    0<alignedLocalizationRadius K β :=
  potential_radius_pos (aligned_thickness_spec K).1 (aligned_potential_continuousAt K hβ (aligned_thickness_spec K).1) (aligned_potential_min K β)
theorem aligned_localization_radius_le_one (K : DiameterAlignedBody) (β : ℝ) :
    alignedLocalizationRadius K β≤1:=potential_radius_le_one (aligned_thickness_spec K).1
theorem aligned_localization_radius_cubic (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β)
    (hν : 1≤alignedThreshold K β) : 1/512≤alignedThreshold K β*(alignedLocalizationRadius K β)^3 := by
  let r:=alignedLocalizationRadius K β
  let ν:=alignedThreshold K β
  have hr:0<r:=aligned_localization_radius_pos K hβ
  by_cases h : 1/8≤r
  · have H:=pow_le_pow_left₀ (show 0≤(1/8:ℝ) by norm_num) h 3
    have H':=mul_le_mul hν H (by norm_num : 0≤(1/8:ℝ)^3) (aligned_threshold_pos K hβ).le
    norm_num at H'
    exact H'
  · have ht : 0≤2*r:=by positivity
    have ht' : 2*r≤1/4:=by linarith
    have hX:=aligned_long_side_spec K ht ht'
    have hD : potentialRadius (alignedPotential K β) (alignedMaxWidthPoint K)< |alignedLongSidePoint K (2*r)-alignedMaxWidthPoint K| := by
      rw [hX.2.1];change r<2*r;linarith
    have hV:=potential_radius_outside (aligned_thickness_spec K).1 hX.1 hD
    rw [hX.2.1] at hV
    have H:=mul_le_mul_of_nonneg_left (aligned_long_side_potential K hβ ht ht') (sq_nonneg (2*r))
    have hL:=hV.trans_le H
    change 1/512≤ν*r^3
    nlinarith
#print axioms aligned_potential_continuousAt
#print axioms aligned_localization_radius_pos
#print axioms aligned_localization_radius_le_one
#print axioms aligned_localization_radius_cubic
end RobinFull
