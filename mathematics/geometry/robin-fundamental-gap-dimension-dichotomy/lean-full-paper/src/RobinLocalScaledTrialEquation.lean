import RobinLocalTrialSequence
import RobinAnisotropicCross
import RobinLocalTrialSurplus
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1900000
theorem local_scaled_trial_equation (K:DiameterAlignedBody) {β E l t:ℝ} (hβ:0<β) (hlt:l≤t)
    (hS:∀ s∈Icc l t,localizedAxial K β hβ s∈Ioo (0:ℝ) 1)
    (hW:∀ s∈Icc l t,1/2≤localizedWidth K β hβ s)
    {g:ℝ→ℝ} (hg:Measurable g) {G:ℝ} (hG:0≤G) (hGb:∀ x,|g x|≤G) (hs:∀ x∉Icc l t,g x=0)
    (u v:H1 (alignedRobinRegion K)) (hu:WeakRobinEigen (alignedRobinCentered K) β E u)
    (hV:let f:=fun x=>g ((x-localizedCenter K β hβ)/alignedLocalizationRadius K β)/sqrt (alignedLocalizationRadius K β*alignedThickness K)
      let F:=localPhysicalTrial K β (localizedAxial K β hβ l) (localizedAxial K β hβ t) f
      Continuous F ∧ (H1Mass (alignedRobinRegion K) v:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] F ∧
      (H1Trace (alignedRobinCentered K) v:Point 2→ℝ)=ᵐ[alignedSurface K] F ∧
      ∀ i:Fin 2,(partialMap (alignedRobinRegion K).carrier i v.val:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier]
        fun z=>lineDeriv ℝ F z (EuclideanSpace.single i 1)) :
    let D:=localizedRegion K β hβ
    let U:=localizedLift K β hβ u
    let V:=localizedLift K β hβ v
    let r:=alignedLocalizationRadius K β
    ⟪globalPartial D V 0,globalPartial D U 0⟫_ℝ+
      (∫ z,r^2*(alignedFiberGround K β (localizedAxial K β hβ (euclideanX z))-E)*H1Mass D V z*H1Mass D U z ∂BulkMeasure D.carrier)+
      ((∫ s,localizedSurplusWeight K β hβ 0 g s*localizedEndpointTrace K β hβ u 0 s)+
      (∫ s,localizedSurplusWeight K β hβ 1 g s*localizedEndpointTrace K β hβ u 1 s))=0 := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  let D:=localizedRegion K β hβ
  let U:=localizedLift K β hβ u
  let V:=localizedLift K β hβ v
  let L:=localizedAxial K β hβ l
  let T:=localizedAxial K β hβ t
  let f (x:ℝ):=g ((x-c)/r)/sqrt (r*e)
  let F:=localPhysicalTrial K β L T f
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  have hSqrt:0<sqrt (r*e):=Real.sqrt_pos.2 (mul_pos hr he)
  have hL:0<L:=(hS l ⟨le_rfl,hlt⟩).1
  have hT:T<1:=(hS t ⟨hlt,le_rfl⟩).2
  have hEq (x:ℝ):(x-c)/r∈Icc l t ↔ x∈Icc L T:=by
    change _↔x∈Icc (c+r*l) (c+r*t)
    constructor
    · intro h
      exact ⟨by have H:=(le_div_iff₀ hr).mp h.1;linarith,by have H:=(div_le_iff₀ hr).mp h.2;linarith⟩
    · intro h
      exact ⟨(le_div_iff₀ hr).mpr (by linarith [h.1]),(div_le_iff₀ hr).mpr (by linarith [h.2])⟩
  have hf:∀ x∉Icc L T,f x=0:=by
    intro x hx;unfold f;rw [hs _ (fun h=>hx ((hEq x).mp h)),zero_div]
  have hf':∀ x∉Icc L T,g ((x-c)/r)=0:=fun x hx=>hs _ (fun h=>hx ((hEq x).mp h))
  have hX (x:ℝ):localizedAxial K β hβ ((x-c)/r)=x:=by change c+r*((x-c)/r)=x;field_simp [hr.ne'];ring
  have hW':∀ x∈Icc L T,1/2≤physicalCoreWidth K x:=by
    intro x hx
    simpa only [localizedWidth,physicalCoreWidth,hX] using hW _ ((hEq x).mpr hx)
  have hFb:∀ x,|f x|≤G/sqrt (r*e):=by intro x;unfold f;rw [abs_div,abs_of_pos hSqrt];exact div_le_div_of_nonneg_right (hGb _) hSqrt.le
  have hBound:∀ z,|F z|≤G/sqrt (r*e):=by
    intro z;unfold F localPhysicalTrial clampedModeTrial;rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hFb _)
  change Continuous F ∧ _ at hV
  have H:=scaled_mode_weak_equation K hβ hW' hf hV.1 (div_nonneg hG hSqrt.le) hFb u v hu hV.2.1 hV.2.2.1 hV.2.2.2
  have H':=local_trial_surplus_readout K hβ hL hT hg hf' u (fun _=>rfl) hV.1 (div_nonneg hG hSqrt.le) hBound
  change ⟪partialMap D.carrier 0 V.val,partialMap D.carrier 0 U.val⟫_ℝ+_+_ =0 at H
  rw [H'] at H
  change ⟪globalPartial D V 0,globalPartial D U 0⟫_ℝ+_+_=0
  rw [globalPartial,globalPartial,zero_extend_inner]
  exact H
#print axioms local_scaled_trial_equation
end RobinFull
