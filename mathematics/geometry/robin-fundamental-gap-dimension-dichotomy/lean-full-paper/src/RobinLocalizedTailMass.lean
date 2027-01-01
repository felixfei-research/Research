import RobinLocalizedWeightReadout
import RobinLocalizedSublevels
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1600000
theorem localized_lift_tail_mass (K : DiameterAlignedBody) {β E C : ℝ} (hβ:0<β)
    (u:H1 (alignedRobinRegion K)) (hu:WeakRobinEigen (alignedRobinCentered K) β E u)
    (hm:‖H1Mass (alignedRobinRegion K) u‖=1)
    (hE:(alignedLocalizationRadius K β)^2*(E-alignedThreshold K β)≤C)
    {R:ℝ} (hR:3≤R) :
    (∫ z in {z:Point 2|R≤ |euclideanX z|},(H1Mass (localizedRegion K β hβ) (localizedLift K β hβ u) z)^2
      ∂BulkMeasure (localizedRegion K β hβ).carrier)≤16*C/R := by
  let J:=alignedRobinRegion K
  let D:=localizedRegion K β hβ
  let r:=alignedLocalizationRadius K β
  let ν:=alignedThreshold K β
  let U:=localizedLift K β hβ u
  let A:=R/(16*r^2)
  let q:=alignedClippedPotential K β A
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have hR0:0<R:=by linarith
  have hA:0<A:=div_pos hR0 (by positivity)
  have hq:Measurable q:=measurable_const.min (measurable_const.max ((aligned_fiber_ground_measurable K β).sub measurable_const))
  have hq0 (x:ℝ):0≤q x:=le_min hA.le (le_max_left _ _)
  have hqB (x:ℝ):q x≤A:=min_le_left _ _
  have hLower:=aligned_shifted_physical_lower K hβ hA.le u hu hm
  have H : (∫ z,q (euclideanX z)*(H1Mass J u z)^2 ∂BulkMeasure J.carrier)≤E-ν:=by
    have h1:=sq_nonneg ‖partialMap J.carrier 0 u.val‖
    have h2:=mul_nonneg (show 0≤π^2/(alignedThickness K)^2 by positivity) (sq_nonneg ‖alignedRemainderLp K β (H1Mass J u)‖)
    linarith only [hLower,h1,h2]
  have hI:=localized_lift_weight_integral K hβ u hq
  change (∫ z,q (localizedAxial K β hβ (euclideanX z))*(H1Mass D U z)^2 ∂BulkMeasure D.carrier)=_ at hI
  rw [←hI] at H
  let S:Set (Point 2):={z|R≤ |euclideanX z|}
  have hS:MeasurableSet S:=measurableSet_le measurable_const (continuous_abs.comp euclideanX_lipschitz.continuous).measurable
  have hF:Integrable (fun z=>(H1Mass D U z)^2) (BulkMeasure D.carrier):=(Lp.memLp (H1Mass D U)).integrable_sq
  have hB : Integrable (fun z=>q (localizedAxial K β hβ (euclideanX z))*(H1Mass D U z)^2) (BulkMeasure D.carrier):=by
    apply hF.bdd_mul' (c:=A)
    · exact (hq.comp ((continuous_const.add (continuous_const.mul euclideanX_lipschitz.continuous)).measurable)).aestronglyMeasurable
    · exact ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (hq0 _)];exact hqB _
  have hP : ∀ᵐ z ∂BulkMeasure D.carrier,A*S.indicator (fun z=>(H1Mass D U z)^2) z≤
      q (localizedAxial K β hβ (euclideanX z))*(H1Mass D U z)^2 := by
    filter_upwards [ae_restrict_mem D.open_carrier.measurableSet] with z hz
    by_cases hZ:z∈S
    · rw [indicator_of_mem hZ]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hX := (localized_region_box K hβ hz).1
      have hTail:=localized_potential_tail K hβ hX (hR.trans hZ)
      have hQ: R/16≤r^2*alignedPotential K β (localizedAxial K β hβ (euclideanX z)):=by
        exact (div_le_div_of_nonneg_right hZ (by norm_num)).trans hTail
      have hQ' : A≤alignedPotential K β (localizedAxial K β hβ (euclideanX z)):=by
        apply (div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hr))).mpr
        nlinarith
      unfold q alignedClippedPotential
      rw [aligned_ground_eq_mu K β hX]
      exact le_min le_rfl (hQ'.trans (le_max_right _ _))
    · rw [indicator_of_notMem hZ,mul_zero]
      exact mul_nonneg (hq0 _) (sq_nonneg _)
  have hh:=integral_mono_ae ((hF.indicator hS).const_mul A) hB hP
  rw [integral_const_mul,integral_indicator hS] at hh
  have hBound:=hh.trans H
  change (∫ z in S,(H1Mass D U z)^2 ∂BulkMeasure D.carrier)≤16*C/R
  apply (le_div_iff₀ hR0).mpr
  have HH:=mul_le_mul_of_nonneg_left hBound (show 0≤r^2 by positivity)
  have hEq:r^2*A=R/16:=by dsimp [A];field_simp [hr.ne']
  rw [←mul_assoc,hEq] at HH
  linarith only [HH,hE]
#print axioms localized_lift_tail_mass
end RobinFull
