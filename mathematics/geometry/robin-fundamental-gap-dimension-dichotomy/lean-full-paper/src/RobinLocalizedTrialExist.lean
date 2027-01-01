import RobinLocalTrialSurplus
import RobinScaledModeWeakEquation
import RobinLocalizedTrialAxial
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal InnerProductSpace ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2000000
theorem localized_trial_exists (K:DiameterAlignedBody) {β l t:ℝ} (hβ:0<β) (hlt:l<t)
    (hS:∀ s∈Icc l t,localizedAxial K β hβ s∈Ioo (0:ℝ) 1)
    (hW:∀ s∈Icc l t,1/2≤localizedWidth K β hβ s)
    {Lg:NNReal} {g:ℝ→ℝ} (hg:LipschitzWith Lg g) (hgc:HasCompactSupport g) (hSupp:tsupport g⊆Ioo l t) :
    ∃ v:H1 (alignedRobinRegion K),∃ L:NNReal,LipschitzWith L (localPhysicalTrial K β (localizedAxial K β hβ l) (localizedAxial K β hβ t)
      (fun x=>g ((x-localizedCenter K β hβ)/alignedLocalizationRadius K β)/sqrt (alignedLocalizationRadius K β*alignedThickness K))) ∧
      let f:=fun x=>g ((x-localizedCenter K β hβ)/alignedLocalizationRadius K β)/sqrt (alignedLocalizationRadius K β*alignedThickness K)
      let F:=localPhysicalTrial K β (localizedAxial K β hβ l) (localizedAxial K β hβ t) f
      (H1Mass (alignedRobinRegion K) v:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] F ∧
      (H1Trace (alignedRobinCentered K) v:Point 2→ℝ)=ᵐ[alignedSurface K] F ∧
      ∀ i:Fin 2,(partialMap (alignedRobinRegion K).carrier i v.val:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier]
        fun z=>lineDeriv ℝ F z (EuclideanSpace.single i 1) := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  let L:=localizedAxial K β hβ l
  let T:=localizedAxial K β hβ t
  let f (x:ℝ):=g ((x-c)/r)/sqrt (r*e)
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  have hs:0<sqrt (r*e):=Real.sqrt_pos.2 (mul_pos hr he)
  have hL:0<L:=(hS l ⟨le_rfl,hlt.le⟩).1
  have hT:T<1:=(hS t ⟨hlt.le,le_rfl⟩).2
  have hLT:L≤T:=by change c+r*l≤c+r*t;gcongr
  have hx (x:ℝ) (hx:x∈Icc L T): (x-c)/r∈Icc l t:=by
    constructor
    · apply (le_div_iff₀ hr).mpr
      have H:c+r*l≤x:=hx.1
      linarith
    · apply (div_le_iff₀ hr).mpr
      have H:x≤c+r*t:=hx.2
      linarith
  have hX (x:ℝ):localizedAxial K β hβ ((x-c)/r)=x:=by change c+r*((x-c)/r)=x;field_simp [hr.ne'];ring
  have hW':∀ x∈Icc L T,1/2≤physicalCoreWidth K x:=by
    intro x h
    have H:=hW _ (hx x h)
    simpa only [localizedWidth,physicalCoreWidth,hX] using H
  obtain ⟨G,hG,hGb⟩:=continuous_compact_abs_bound hg.continuous hgc
  have hF:∀ x,|f x|≤G/sqrt (r*e):=by
    intro x;unfold f;rw [abs_div,abs_of_pos hs];exact div_le_div_of_nonneg_right (hGb _) hs.le
  have hAff:LipschitzWith (Real.toNNReal r⁻¹) (fun x:ℝ=>(x-c)/r):=by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq,Real.dist_eq,show (x-c)/r-(y-c)/r=(x-y)/r by ring,abs_div,abs_of_pos hr,
      Real.coe_toNNReal _ (inv_nonneg.mpr hr.le)]
    rw [div_eq_mul_inv,mul_comm]
  have hLip: LipschitzWith ((Lg*Real.toNNReal r⁻¹)*(Real.toNNReal (sqrt (r*e))⁻¹)) f:=by
    rw [←lipschitzOnWith_univ]
    have hG':LipschitzOnWith (Lg*Real.toNNReal r⁻¹) (fun x=>g ((x-c)/r)) univ:=(hg.comp hAff).lipschitzOnWith
    have hG'':LipschitzOnWith (((Lg*Real.toNNReal r⁻¹:NNReal):ℝ)/sqrt (r*e)).toNNReal f univ:=by
      apply real_lip_div_const (by positivity : (0:ℝ)≤((Lg*Real.toNNReal r⁻¹:NNReal):ℝ)) _ hs
      rw [Real.toNNReal_coe];exact hG'
    convert hG'' using 1
    ext
    simp [div_eq_mul_inv,Real.toNNReal_mul] <;> positivity
  obtain ⟨A,hA⟩:=local_physical_trial_lipschitz K hβ hL hT hLT hW' hLip (div_nonneg hG hs.le) hF
  obtain ⟨v,hM,hP⟩:=lipschitz_physical_H1 (alignedRobinRegion K) hA
  exact ⟨v,A,hA,hM,lipschitz_physical_trace (alignedRobinCentered K) hA v hM,hP⟩
#print axioms localized_trial_exists
end RobinFull
