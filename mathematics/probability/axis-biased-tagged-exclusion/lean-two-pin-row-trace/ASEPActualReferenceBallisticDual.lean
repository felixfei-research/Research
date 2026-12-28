import ASEPActualReferenceResolventDualCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualReferencePaperEnergy (n:ℕ) (lam:ℝ) (f:FiberPairLp):ℝ:=
  actualReferenceResolventForm n lam (1/2) f f

def actualReferencePaperAuxDual (n:ℕ) (lam t:ℝ) (hlam:0<lam) (ht:1≤t) (f:FiberPairLp):ℝ:=
  (inner ℂ f (actualReferenceResolventInverse n lam (t/2) hlam (by positivity) f)).re

theorem actualReferencePaperAuxDual_nonneg (n:ℕ) (lam t:ℝ) (hlam:0<lam) (ht:1≤t) (f:FiberPairLp):
    0≤actualReferencePaperAuxDual n lam t hlam ht f:=by
  let g:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) f
  have he:actualReferenceResolventOperator n lam (t/2) g=f:=by
    change (actualReferenceResolventOperator n lam (t/2)*actualReferenceResolventInverse n lam (t/2) hlam (by positivity)) f=f
    rw [actualReferenceResolvent_mul_inverse,ContinuousLinearMap.one_apply]
  have h:=actualReferenceResolventForm_nonneg n lam (t/2) hlam.le (by positivity) g
  unfold actualReferenceResolventForm at h
  rw [he] at h
  change 0≤(inner ℂ f g).re
  have h' := congrArg Complex.re (inner_conj_symm (𝕜:=ℂ) g f)
  change (star (inner ℂ f g)).re=(inner ℂ g f).re at h'
  have hh:(inner ℂ f g).re=(inner ℂ g f).re:=by simpa only [Complex.star_def,Complex.conj_re] using h'
  rw [hh]
  exact h

theorem actualReferencePaperAuxEnergy_le (n:ℕ) (lam t:ℝ) (hlam:0<lam) (ht:1≤t) (f:FiberPairLp):
    actualReferenceResolventForm n lam (t/2) f f≤t*actualReferencePaperEnergy n lam f:=by
  unfold actualReferencePaperEnergy
  rw [actualReferenceResolventForm_diag,actualReferenceResolventForm_diag]
  have h:=mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg hlam.le (sq_nonneg ‖f‖))
  nlinarith

theorem actualReferencePaperEnergyDualComparison (n:ℕ) (lam t:ℝ) (hlam:0<lam) (ht:1≤t) (f:FiberPairLp):
    ‖f‖^2≤Real.sqrt t*Real.sqrt (actualReferencePaperEnergy n lam f)*
      Real.sqrt (actualReferencePaperAuxDual n lam t hlam ht f):=by
  have h:=actualReferenceResolventDualCauchy n lam (t/2) hlam (by positivity) f
  have hD:=actualReferencePaperAuxDual_nonneg n lam t hlam ht f
  change ‖f‖^4≤actualReferenceResolventForm n lam (t/2) f f*actualReferencePaperAuxDual n lam t hlam ht f at h
  have hbound:=h.trans (mul_le_mul_of_nonneg_right (actualReferencePaperAuxEnergy_le n lam t hlam ht f) hD)
  have hA:0≤actualReferencePaperEnergy n lam f:=actualReferenceResolventForm_nonneg n lam (1/2) hlam.le (by norm_num) f
  apply (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hA,Real.sq_sqrt hD]
  convert hbound using 1 <;> ring

#print axioms actualReferencePaperEnergyDualComparison
end
end ASEPTwoPin
