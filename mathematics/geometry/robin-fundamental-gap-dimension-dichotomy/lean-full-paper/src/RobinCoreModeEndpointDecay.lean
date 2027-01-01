import RobinCoreTrialMassReadout
import RobinMovingRootRegularity
noncomputable section
open Set Filter Real
open scoped Topology
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1100000
theorem slice_mode_endpoint_values {l r β:ℝ} (hlr:l<r) :
    sliceShiftMode l r β l=cos (evenRoot (sliceHalfWidth l r*β)) ∧
    sliceShiftMode l r β r=cos (evenRoot (sliceHalfWidth l r*β)) := by
  let a:=sliceHalfWidth l r
  have ha:0<a:=by dsimp [a,sliceHalfWidth];linarith
  have h1:l-sliceCenter l r=-a:=by dsimp [sliceCenter,a,sliceHalfWidth];ring
  have h2:r-sliceCenter l r=a:=by dsimp [sliceCenter,a,sliceHalfWidth];ring
  unfold sliceShiftMode sliceCosMode
  rw [h1,h2]
  change cos (evenRoot (a*β)/a*(-a))=cos (evenRoot (a*β)) ∧ cos (evenRoot (a*β)/a*a)=cos (evenRoot (a*β))
  rw [show evenRoot (a*β)/a*(-a) = -evenRoot (a*β) by field_simp [ha.ne'],
    div_mul_cancel₀ _ ha.ne',cos_neg]
  exact ⟨rfl,rfl⟩
theorem core_mode_endpoint_beta_bound (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β)
    {x:ℝ} (hx:x∈Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) :
    β*(alignedThickness K)^2*(sliceShiftMode (K.floor x) (K.roof x) β (K.roof x))^2≤
      4*(1+π/2)^2*alignedThickness K ∧
    β*(alignedThickness K)^2*(sliceShiftMode (K.floor x) (K.roof x) β (K.floor x))^2≤
      4*(1+π/2)^2*alignedThickness K := by
  let e:=alignedThickness K
  let w:=K.width x
  let η:=w*β/2
  have he:0<e:=(aligned_thickness_spec K).2.1
  have hX : x∈Ioo (0:ℝ) 1:=by
    have H:=core_physical_interval_trim K hβ hx
    have hr:=aligned_localization_radius_pos K hβ
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  have hw:0<w:=sub_pos.mpr (aligned_width_positive K hX)
  have hη:0<η:=by dsimp [η];positivity
  have hW : e/2≤w:=by
    have H:=(core_physical_width_bound K hβ hLarge hx).1
    change 1/2≤w/e at H
    linarith [(le_div_iff₀ he).mp H]
  have hR:=even_root_boundary_decay hη
  have hηB : β*e≤4*η:=by dsimp [η];nlinarith [mul_nonneg hβ.le (show 0≤2*w-e by linarith)]
  have hC0:0≤cos (evenRoot η):=hR.1
  have h1:=pow_le_pow_left₀ (mul_nonneg (by linarith) hC0) hR.2 2
  have h2 : β*e≤4*(1+η)^2:=by nlinarith [sq_nonneg η]
  have h3:=mul_le_mul_of_nonneg_right h2 (sq_nonneg (cos (evenRoot η)))
  have h4 : β*e*(cos (evenRoot η))^2≤4*(1+π/2)^2:=by
    rw [mul_pow] at h1
    nlinarith
  have H:=mul_le_mul_of_nonneg_right h4 he.le
  have hE:=slice_mode_endpoint_values (β:=β) (aligned_width_positive K hX)
  have hEq : sliceHalfWidth (K.floor x) (K.roof x)*β=η:=by unfold sliceHalfWidth η w DiameterAlignedBody.width;ring
  rw [hEq] at hE
  rw [hE.1,hE.2]
  constructor <;> change β*e^2*cos (evenRoot η)^2≤4*(1+π/2)^2*e <;> nlinarith
#print axioms slice_mode_endpoint_values
#print axioms core_mode_endpoint_beta_bound
end RobinFull
