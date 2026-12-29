import ASEPActualPalmEmptyArrowTransport
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def actualPalmDetourReadout (p:Fin 4→ℝ) (i j:Fin 4):ActualPalmArrowL2→L[ℂ] ℂ:=
  let e:=actualPalmDirection (actualNearestTagKind i)
  let w:=actualPalmDirection (actualNearestTagKind j)
  (Real.sqrt (p i):ℂ)⁻¹ • seqEvalCLM _ (i,Sum.inr (),∅)+
  (Real.sqrt (p j):ℂ)⁻¹ • seqEvalCLM _ (j,Sum.inl e,∅)-
  (Real.sqrt (p i):ℂ)⁻¹ • seqEvalCLM _ (i,Sum.inl w,∅)-
  (Real.sqrt (p i):ℂ)⁻¹ • seqEvalCLM _ (i,Sum.inl (w-e),∅)-
  (Real.sqrt (p j):ℂ)⁻¹ • seqEvalCLM _ (j,Sum.inl (-e),∅)

theorem actualPalmDetourGeometry (i j:Fin 4)
    (hij:(i.val < 2 ∧ 2 ≤ j.val)∨(j.val < 2 ∧ 2 ≤ i.val)):
    let e:=actualPalmDirection (actualNearestTagKind i)
    let w:=actualPalmDirection (actualNearestTagKind j)
    e≠0∧w≠0∧e+w≠0∧w-e≠0∧e≠w:=by
  fin_cases i <;> fin_cases j <;> simp [actualNearestTagKind,actualPalmDirection] at hij ⊢ <;> decide

theorem actualPalmDirectionalBulkEmpty (ρ:ℝ) (z x:Site) (hz:z≠0) (hx:x≠0) (hy:x+z≠0)
    (g:Finset Site→ℂ):
    actualPalmBulkSiteOperator ρ z x g ∅=(Real.sqrt (ρ*(1-ρ)):ℂ)*
      (g {squeezeSite (x+z)}-g {squeezeSite x}):=by
  have h:x≠ -z:=fun he=>hy (by rw [he];simp)
  unfold actualPalmBulkSiteOperator
  rw [if_neg (not_or.mpr ⟨hx,h⟩)]
  apply actualPalmBulkDirectedEmptyTransport
  intro he
  have H:=congrArg unSqueezeSite he
  rw [unSqueeze_squeeze x hx,unSqueeze_squeeze (x+z) hy] at H
  exact hz (add_left_cancel (show x+z=x+0 by simpa using H.symm))

theorem actualPalmDetourGradientEmptyCancellation (ρ:ℝ) (p:Fin 4→ℝ) (i j:Fin 4)
    (hi:0<p i) (hj:0<p j) (hij:(i.val < 2 ∧ 2 ≤ j.val)∨(j.val < 2 ∧ 2 ≤ i.val))
    (g:Finset Site→ℂ) (G:ActualPalmArrowL2)
    (hG:∀d,G d=actualPalmArrowGradientCoeff ρ p g d):
    actualPalmDetourReadout p i j G=0:=by
  let e:=actualPalmDirection (actualNearestTagKind i)
  let w:=actualPalmDirection (actualNearestTagKind j)
  obtain ⟨he,hw,hew,hwe,hn⟩:=actualPalmDetourGeometry i j hij
  have he':e≠0:=he
  have hw':w≠0:=hw
  have h2:w+e≠0:=by simpa [add_comm] using hew
  have h3:w-e+e≠0:=by simpa using hw
  have h4:-e+w≠0:=by simpa [sub_eq_add_neg,add_comm] using hwe
  have h5:-e≠0:=neg_ne_zero.mpr he
  have hi':(Real.sqrt (p i):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hi).ne'
  have hj':(Real.sqrt (p j):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hj).ne'
  unfold actualPalmDetourReadout
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change (Real.sqrt (p i):ℂ)⁻¹*G (i,Sum.inr (),∅)+
    (Real.sqrt (p j):ℂ)⁻¹*G (j,Sum.inl e,∅)-
    (Real.sqrt (p i):ℂ)⁻¹*G (i,Sum.inl w,∅)-
    (Real.sqrt (p i):ℂ)⁻¹*G (i,Sum.inl (w-e),∅)-
    (Real.sqrt (p j):ℂ)⁻¹*G (j,Sum.inl (-e),∅)=0
  simp_rw [hG,actualPalmArrowGradientCoeff,←mul_assoc,inv_mul_cancel₀ hi',inv_mul_cancel₀ hj',one_mul]
  rw [actualPalmTagEmptyTransport,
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
#print axioms actualPalmDetourReadout
#print axioms actualPalmDetourGeometry
#print axioms actualPalmDirectionalBulkEmpty
#print axioms actualPalmDetourGradientEmptyCancellation
end
end ASEPTwoPin
