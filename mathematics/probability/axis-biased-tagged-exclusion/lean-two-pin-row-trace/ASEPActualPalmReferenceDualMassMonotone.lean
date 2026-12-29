import ASEPActualPalmCompletedPlateauTrueStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

theorem actualReferencePaperAuxDualVariational (n:ℕ) (lam t:ℝ) (hlam:0<lam) (ht:1≤t)
    (f g:FiberPairLp):
    2*(inner ℂ g f).re-actualReferenceResolventForm n lam (t/2) g g≤
      actualReferencePaperAuxDual n lam t hlam ht f:=by
  let z:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) f
  have hz:actualReferenceResolventOperator n lam (t/2) z=f:=by
    change (actualReferenceResolventOperator n lam (t/2)*actualReferenceResolventInverse n lam (t/2) hlam (by positivity)) f=f
    rw [actualReferenceResolvent_mul_inverse,ContinuousLinearMap.one_apply]
  have h:=actualReferenceResolventForm_nonneg n lam (t/2) hlam.le (by positivity) (g-(1:ℝ) • z)
  change 0≤actualReferenceResolventForm n lam (t/2) (g-((1:ℝ):ℂ) • z) (g-((1:ℝ):ℂ) • z) at h
  rw [actualReferenceResolventForm_sub_smul] at h
  have he:actualReferenceResolventForm n lam (t/2) g z=(inner ℂ g f).re:=by unfold actualReferenceResolventForm;rw [hz]
  have he':actualReferenceResolventForm n lam (t/2) z z=actualReferencePaperAuxDual n lam t hlam ht f:=by
    unfold actualReferenceResolventForm actualReferencePaperAuxDual
    rw [hz]
    change (inner ℂ z f).re=(inner ℂ f z).re
    rw [←inner_conj_symm f z]
    simp only [Complex.conj_re]
  rw [he,he'] at h
  linarith

theorem actualReferencePaperAuxDualMassMonotone (n:ℕ) (lam μ t:ℝ) (hlam:0<lam) (hμ:0<μ) (ht:1≤t)
    (hm:lam≤μ) (f:FiberPairLp):
    actualReferencePaperAuxDual n μ t hμ ht f≤actualReferencePaperAuxDual n lam t hlam ht f:=by
  let z:=actualReferenceResolventInverse n μ (t/2) hμ (by positivity) f
  have hz:actualReferenceResolventOperator n μ (t/2) z=f:=by
    change (actualReferenceResolventOperator n μ (t/2)*actualReferenceResolventInverse n μ (t/2) hμ (by positivity)) f=f
    rw [actualReferenceResolvent_mul_inverse,ContinuousLinearMap.one_apply]
  have he:actualReferenceResolventForm n μ (t/2) z z=actualReferencePaperAuxDual n μ t hμ ht f:=by
    unfold actualReferenceResolventForm actualReferencePaperAuxDual
    rw [hz]
    change (inner ℂ z f).re=(inner ℂ f z).re
    rw [←inner_conj_symm f z]
    simp only [Complex.conj_re]
  have hB:actualReferenceResolventForm n lam (t/2) z z≤actualReferenceResolventForm n μ (t/2) z z:=by
    rw [actualReferenceResolventForm_diag,actualReferenceResolventForm_diag]
    gcongr
  have hh:actualReferenceResolventForm n μ (t/2) z z=(inner ℂ z f).re:=by unfold actualReferenceResolventForm;rw [hz]
  have h:=actualReferencePaperAuxDualVariational n lam t hlam ht f z
  linarith

#print axioms actualReferencePaperAuxDualVariational
#print axioms actualReferencePaperAuxDualMassMonotone
end
end ASEPTwoPin
