import RobinCoreModeEndpointDecay
import RobinAlignedSurfaceCoarea
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1300000
theorem sqrt_slope_surplus (t:ℝ):0≤sqrt (1+t^2)-1 ∧ sqrt (1+t^2)-1≤t^2/2 := by
  have H:=sq_sqrt (show 0≤1+t^2 by positivity)
  have h0:=sqrt_nonneg (1+t^2)
  have h1:1≤sqrt (1+t^2):=by
    apply (sq_le_sq₀ zero_le_one h0).mp;rw [H];nlinarith [sq_nonneg t]
  exact ⟨sub_nonneg.mpr h1,by nlinarith [sq_nonneg (sqrt (1+t^2)-1)]⟩
def coreTrialSurfaceSurplus (K : DiameterAlignedBody) (β:ℝ) (hβ:0<β) (g:ℝ→ℝ) (x:ℝ):=
  β*((sqrt (1+(deriv K.roof x)^2)-1)*(physicalCoreTrial K β hβ g (alignedRoofMap K x))^2+
    (sqrt (1+(deriv K.floor x)^2)-1)*(physicalCoreTrial K β hβ g (alignedFloorMap K x))^2)
theorem core_trial_surplus_bound_pointwise (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β)
    {g:ℝ→ℝ} (hSupp:∀ x∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ),g x=0)
    {x:ℝ} (hx:x∈Ioo (0:ℝ) 1) :
    coreTrialSurfaceSurplus K β hβ g x≤
      (256*(1+π/2)^2*alignedThickness K/(alignedLocalizationRadius K β)^2)*(g x)^2 := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  have hr:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  let f:=physicalCoreTrial K β hβ g
  by_cases hX:x∈Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)
  · have hSlope:=aligned_roof_floor_slope_bound K (show 0<r/8 from div_pos hr (by norm_num)) (core_physical_interval_trim K hβ hX)
    have hR : f (alignedRoofMap K x)=g x*sliceShiftMode (K.floor x) (K.roof x) β (K.roof x) := by
      unfold alignedRoofMap alignedRoofExt
      simp only [Set.piecewise,hx,if_true]
      exact physical_core_trial_value K hβ hSupp hx ⟨(aligned_width_positive K hx).le,le_rfl⟩
    have hF : f (alignedFloorMap K x)=g x*sliceShiftMode (K.floor x) (K.roof x) β (K.floor x) := by
      unfold alignedFloorMap alignedFloorExt
      simp only [Set.piecewise,hx,if_true]
      exact physical_core_trial_value K hβ hSupp hx ⟨le_rfl,(aligned_width_positive K hx).le⟩
    have hE:=core_mode_endpoint_beta_bound K hβ hLarge hX
    have hSq (d:ℝ) (hd:|d| ≤e/(r/8)) : sqrt (1+d^2)-1≤32*e^2/r^2 := by
      have H:=pow_le_pow_left₀ (abs_nonneg d) hd 2
      rw [sq_abs,div_pow,div_pow] at H
      have h1: d^2/2≤32*e^2/r^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
        have h2: d^2*r^2≤64*e^2 := by
          have h3:=(le_div_iff₀ (div_pos (sq_pos_of_pos hr) (by norm_num : 0<(8:ℝ)^2))).mp H
          nlinarith
        nlinarith
      exact (sqrt_slope_surplus d).2.trans h1
    have hDR:=hSq (deriv K.roof x) hSlope.1
    have hDF:=hSq (deriv K.floor x) hSlope.2
    have hTerm (d a : ℝ) (hd:sqrt (1+d^2)-1≤32*e^2/r^2)
        (ha:β*e^2*a^2≤4*(1+π/2)^2*e) :
        β*((sqrt (1+d^2)-1)*(g x*a)^2)≤(128*(1+π/2)^2*e/r^2)*(g x)^2 := by
      calc
        _≤β*((32*e^2/r^2)*(g x*a)^2):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (sq_nonneg _)) hβ.le
        _=(32/r^2)*(g x)^2*(β*e^2*a^2):=by ring
        _≤(32/r^2)*(g x)^2*(4*(1+π/2)^2*e):=mul_le_mul_of_nonneg_left ha (by positivity)
        _=_:=by ring
    unfold coreTrialSurfaceSurplus
    change β*((sqrt (1+(deriv K.roof x)^2)-1)*(f (alignedRoofMap K x))^2+
      (sqrt (1+(deriv K.floor x)^2)-1)*(f (alignedFloorMap K x))^2)≤_
    rw [hR,hF]
    have h1:=hTerm (deriv K.roof x) (sliceShiftMode (K.floor x) (K.roof x) β (K.roof x)) hDR hE.1
    have h2:=hTerm (deriv K.floor x) (sliceShiftMode (K.floor x) (K.roof x) β (K.floor x)) hDF hE.2
    change _≤(256*(1+π/2)^2*e/r^2)*(g x)^2
    rw [mul_add]; exact (add_le_add h1 h2).trans_eq (by ring)
  · have h0:=hSupp x hX
    have hR : f (alignedRoofMap K x)=0:=by
      unfold f physicalCoreTrial clampedModeTrial alignedRoofMap
      simp only [planeCart_x,h0,zero_mul]
    have hF : f (alignedFloorMap K x)=0:=by
      unfold f physicalCoreTrial clampedModeTrial alignedFloorMap
      simp only [planeCart_x,h0,zero_mul]
    unfold coreTrialSurfaceSurplus
    change β*((sqrt (1+(deriv K.roof x)^2)-1)*(f (alignedRoofMap K x))^2+
      (sqrt (1+(deriv K.floor x)^2)-1)*(f (alignedFloorMap K x))^2)≤_
    rw [h0,hR,hF];simp
#print axioms sqrt_slope_surplus
#print axioms core_trial_surplus_bound_pointwise
end RobinFull
