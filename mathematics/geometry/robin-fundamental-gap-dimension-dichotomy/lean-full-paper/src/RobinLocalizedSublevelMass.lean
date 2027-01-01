import RobinLocalizedTailMass
import RobinTightGraphCompact
import RobinVariableMulStrong
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1600000
theorem localized_sublevel_measurable (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (A:ℝ) :
    MeasurableSet (localizedSublevel K β hβ A) := by
  have hProj:Measurable (localizedAxial K β hβ):=(continuous_const.add (continuous_const.mul continuous_id)).measurable
  have hS:localizedSublevel K β hβ A =
      localizedProjection K β hβ ∩ {s|(alignedLocalizationRadius K β)^2*(alignedFiberGround K β (localizedAxial K β hβ s)-alignedThreshold K β)≤A}:=by
    ext s
    constructor
    · intro hs
      refine ⟨hs.1,?_⟩
      change (alignedLocalizationRadius K β)^2*(alignedFiberGround K β (localizedAxial K β hβ s)-alignedThreshold K β)≤A
      rw [aligned_ground_eq_mu K β hs.1]
      exact hs.2
    · intro hs
      refine ⟨hs.1,?_⟩
      have h:=hs.2
      change (alignedLocalizationRadius K β)^2*(alignedFiberGround K β (localizedAxial K β hβ s)-alignedThreshold K β)≤A at h
      rw [aligned_ground_eq_mu K β hs.1] at h
      exact h
  rw [hS]
  exact (hProj measurableSet_Ioo).inter (measurableSet_le
    (measurable_const.mul (((aligned_fiber_ground_measurable K β).comp hProj).sub measurable_const)) measurable_const)
theorem localized_sublevel_complement_mass (K:DiameterAlignedBody) {β E C A:ℝ} (hβ:0<β) (hA:0<A)
    (u:H1 (alignedRobinRegion K)) (hu:WeakRobinEigen (alignedRobinCentered K) β E u)
    (hm:‖H1Mass (alignedRobinRegion K) u‖=1)
    (hE:(alignedLocalizationRadius K β)^2*(E-alignedThreshold K β)≤C) :
    (∫ z in {z:Point 2|euclideanX z∉localizedSublevel K β hβ A},
      (globalH1Mass (localizedRegion K β hβ) (localizedLift K β hβ u) z)^2)≤C/A := by
  let J:=alignedRobinRegion K
  let D:=localizedRegion K β hβ
  let r:=alignedLocalizationRadius K β
  let ν:=alignedThreshold K β
  let U:=localizedLift K β hβ u
  let T:=A/r^2
  let q:=alignedClippedPotential K β T
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have hT:0<T:=div_pos hA (by positivity)
  have hq:Measurable q:=measurable_const.min (measurable_const.max ((aligned_fiber_ground_measurable K β).sub measurable_const))
  have hq0 (x:ℝ):0≤q x:=le_min hT.le (le_max_left _ _)
  have hqB (x:ℝ):q x≤T:=min_le_left _ _
  have hLower:=aligned_shifted_physical_lower K hβ hT.le u hu hm
  have H : (∫ z,q (euclideanX z)*(H1Mass J u z)^2 ∂BulkMeasure J.carrier)≤E-ν:=by
    have h1:=sq_nonneg ‖partialMap J.carrier 0 u.val‖
    have h2:=mul_nonneg (show 0≤π^2/(alignedThickness K)^2 by positivity) (sq_nonneg ‖alignedRemainderLp K β (H1Mass J u)‖)
    linarith only [hLower,h1,h2]
  have hI:=localized_lift_weight_integral K hβ u hq
  change (∫ z,q (localizedAxial K β hβ (euclideanX z))*(H1Mass D U z)^2 ∂BulkMeasure D.carrier)=_ at hI
  rw [←hI] at H
  let S:Set (Point 2):={z|euclideanX z∉localizedSublevel K β hβ A}
  have hS:MeasurableSet S:=euclideanX_lipschitz.continuous.measurable (localized_sublevel_measurable K hβ A).compl
  have hF:Integrable (fun z=>(H1Mass D U z)^2) (BulkMeasure D.carrier):=(Lp.memLp (H1Mass D U)).integrable_sq
  have hB : Integrable (fun z=>q (localizedAxial K β hβ (euclideanX z))*(H1Mass D U z)^2) (BulkMeasure D.carrier):=by
    apply hF.bdd_mul' (c:=T)
    · exact (hq.comp ((continuous_const.add (continuous_const.mul euclideanX_lipschitz.continuous)).measurable)).aestronglyMeasurable
    · exact ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (hq0 _)];exact hqB _
  have hP : ∀ᵐ z ∂BulkMeasure D.carrier,T*S.indicator (fun z=>(H1Mass D U z)^2) z≤
      q (localizedAxial K β hβ (euclideanX z))*(H1Mass D U z)^2 := by
    filter_upwards [ae_restrict_mem D.open_carrier.measurableSet] with z hz
    by_cases hZ:z∈S
    · rw [indicator_of_mem hZ]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hX := (localized_region_box K hβ hz).1
      have hTail:A<localizedPotential K β hβ (euclideanX z):=lt_of_not_ge (fun hq=>hZ ⟨hX,hq⟩)
      have hQ':T≤alignedPotential K β (localizedAxial K β hβ (euclideanX z)):=by
        apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
        change A≤_
        unfold localizedPotential at hTail
        nlinarith only [hTail]
      unfold q alignedClippedPotential
      rw [aligned_ground_eq_mu K β hX]
      exact le_min le_rfl (hQ'.trans (le_max_right _ _))
    · rw [indicator_of_notMem hZ,mul_zero]
      exact mul_nonneg (hq0 _) (sq_nonneg _)
  have hh:=integral_mono_ae ((hF.indicator hS).const_mul T) hB hP
  rw [integral_const_mul,integral_indicator hS] at hh
  have hBound:=hh.trans H
  have hResult : (∫ z in S,(H1Mass D U z)^2 ∂BulkMeasure D.carrier)≤C/A := by
    apply (le_div_iff₀ hA).mpr
    have HH:=mul_le_mul_of_nonneg_left hBound (show 0≤r^2 by positivity)
    have hEq:r^2*T=A:=by dsimp [T];field_simp [hr.ne']
    rw [←mul_assoc,hEq] at HH
    linarith only [HH,hE]
  change (∫ z in S,(globalH1Mass D U z)^2)≤_
  rw [←integral_indicator hS]
  have heq : (∫ z,S.indicator (fun z=>(globalH1Mass D U z)^2) z)=
      ∫ z,D.carrier.indicator (S.indicator (fun z=>(H1Mass D U z)^2)) z := by
    apply integral_congr_ae
    filter_upwards [zero_extend_ae D (H1Mass D U)] with z hz
    change globalH1Mass D U z=D.carrier.indicator (H1Mass D U) z at hz
    by_cases hD:z∈D.carrier <;> by_cases hZ:z∈S <;> simp [hD,hZ,hz]
  rw [heq,integral_indicator D.open_carrier.measurableSet,integral_indicator hS]
  exact hResult
#print axioms localized_sublevel_measurable
#print axioms localized_sublevel_complement_mass
end RobinFull
