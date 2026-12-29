import ASEPFiniteRangeTrueEnergyHilbertCompletion
import ASEPActualPalmDetourArrowReadout
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeTagEmptyTransport (ρ:ℝ) (z:Site) (hz:z≠0) (g:Finset Site→ℂ):
    asepFiniteRangeTagMark ρ z g ∅=(Real.sqrt (ρ*(1-ρ)):ℂ)*
      (g {squeezeSite z}-g {squeezeSite (-z)}):=by
  let a:=squeezeSite z
  let b:=squeezeSite (-z)
  let e:=asepFiniteRangePalmEquiv z
  have hba:e.symm a=b:=(Equiv.symm_apply_eq e).2 (asepFiniteRangePalmEquivLanding z hz).symm
  unfold asepFiniteRangeTagMark actualVacancyBlock
  simp [actualPinCreation,pinSlice,actualCylinderPermutationDifference,actualCloudPermutation,hba,a,b,e]
  <;> ring

def asepFiniteRangeDetourReadout (D:Finset Site) (p:Site→ℝ) (i j:{z:Site // z∈D}):ASEPFiniteRangeArrowL2 D→L[ℂ] ℂ:=
  let e:=i.val
  let w:=j.val
  (Real.sqrt (p i.val):ℂ)⁻¹ • seqEvalCLM _ (i,Sum.inr (),∅)+
  (Real.sqrt (p j.val):ℂ)⁻¹ • seqEvalCLM _ (j,Sum.inl e,∅)-
  (Real.sqrt (p i.val):ℂ)⁻¹ • seqEvalCLM _ (i,Sum.inl w,∅)-
  (Real.sqrt (p i.val):ℂ)⁻¹ • seqEvalCLM _ (i,Sum.inl (w-e),∅)-
  (Real.sqrt (p j.val):ℂ)⁻¹ • seqEvalCLM _ (j,Sum.inl (-e),∅)

theorem asepFiniteRangeDetourGradientEmptyCancellation (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (i j:{z:Site // z∈D})
    (hi:0<p i.val) (hj:0<p j.val) (he:i.val≠0) (hw:j.val≠0) (hew:i.val+j.val≠0) (hwe:j.val-i.val≠0)
    (g:Finset Site→ℂ) (G:ASEPFiniteRangeArrowL2 D)
    (hG:∀d,G d=asepFiniteRangeArrowGradientCoeff ρ D p g d):
    asepFiniteRangeDetourReadout D p i j G=0:=by
  let e:=i.val
  let w:=j.val
  have he':e≠0:=he
  have hw':w≠0:=hw
  have h2:w+e≠0:=by simpa [add_comm] using hew
  have h3:w-e+e≠0:=by simpa using hw
  have h4:-e+w≠0:=by simpa [sub_eq_add_neg,add_comm] using hwe
  have h5:-e≠0:=neg_ne_zero.mpr he
  have hi':(Real.sqrt (p i.val):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hi).ne'
  have hj':(Real.sqrt (p j.val):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hj).ne'
  unfold asepFiniteRangeDetourReadout
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change (Real.sqrt (p i.val):ℂ)⁻¹*G (i,Sum.inr (),∅)+
    (Real.sqrt (p j.val):ℂ)⁻¹*G (j,Sum.inl e,∅)-
    (Real.sqrt (p i.val):ℂ)⁻¹*G (i,Sum.inl w,∅)-
    (Real.sqrt (p i.val):ℂ)⁻¹*G (i,Sum.inl (w-e),∅)-
    (Real.sqrt (p j.val):ℂ)⁻¹*G (j,Sum.inl (-e),∅)=0
  simp_rw [hG,asepFiniteRangeArrowGradientCoeff,←mul_assoc,inv_mul_cancel₀ hi',inv_mul_cancel₀ hj',one_mul]
  rw [asepFiniteRangeTagEmptyTransport ρ e he',
    actualPalmDirectionalBulkEmpty ρ w e hw' he' hew,
    actualPalmDirectionalBulkEmpty ρ e w he' hw' h2,
    actualPalmDirectionalBulkEmpty ρ e (w-e) he' hwe h3,
    actualPalmDirectionalBulkEmpty ρ w (-e) hw' h5 h4]
  change (Real.sqrt (ρ*(1-ρ)):ℂ)*(g {squeezeSite e}-g {squeezeSite (-e)})+
    (Real.sqrt (ρ*(1-ρ)):ℂ)*(g {squeezeSite (e+w)}-g {squeezeSite e})-
    (Real.sqrt (ρ*(1-ρ)):ℂ)*(g {squeezeSite (w+e)}-g {squeezeSite w})-
    (Real.sqrt (ρ*(1-ρ)):ℂ)*(g {squeezeSite (w-e+e)}-g {squeezeSite (w-e)})-
    (Real.sqrt (ρ*(1-ρ)):ℂ)*(g {squeezeSite (-e+w)}-g {squeezeSite (-e)})=0
  rw [add_comm w e,sub_add_cancel,show -e+w=w-e by abel]
  ring
#print axioms asepFiniteRangeTagEmptyTransport
#print axioms asepFiniteRangeDetourReadout
#print axioms asepFiniteRangeDetourGradientEmptyCancellation
end
end ASEPTwoPin
