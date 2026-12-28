import ASEPActualReferenceBallisticDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualReferenceAuxDriftDualNorm (n:ℕ) (lam t w x alpha:ℝ) (hlam:0<lam) (ht:1≤t) (f:FiberPairLp):ℝ:=
  w*x^(1+alpha)*Real.sqrt (actualReferencePaperAuxDual n lam t hlam ht f)

theorem actualReferenceBallisticScalarComparison (n:ℕ) (lam t w x alpha ell:ℝ)
    (hlam:0<lam) (ht:1≤t) (hw:0<w) (hx:0≤x) (ha:0<alpha) (ha1:alpha<1)
    (f:FiberPairLp):
    x^2*ell^2*‖f‖^2≤Real.sqrt t/w*x^(1-alpha)*ell^2*
      Real.sqrt (actualReferencePaperEnergy n lam f)*
      actualReferenceAuxDriftDualNorm n lam t w x alpha hlam ht f:=by
  rcases hx.eq_or_lt with h0|hx
  · have hx0:x=0:=h0.symm
    rw [hx0,Real.zero_rpow (by linarith : 1-alpha≠0)]
    simp
  have hp:x^(1-alpha)*x^(1+alpha)=x^2:=by
    rw [←Real.rpow_add hx,show 1-alpha+(1+alpha)=2 by ring,Real.rpow_two]
  have h:=mul_le_mul_of_nonneg_left (actualReferencePaperEnergyDualComparison n lam t hlam ht f) (by positivity:0≤x^2*ell^2)
  apply h.trans_eq
  unfold actualReferenceAuxDriftDualNorm
  have hw0:w≠0:=ne_of_gt hw
  calc
    _=x^(1-alpha)*x^(1+alpha)*ell^2*
      (Real.sqrt t*Real.sqrt (actualReferencePaperEnergy n lam f)*Real.sqrt (actualReferencePaperAuxDual n lam t hlam ht f)):=by rw [hp]
    _=_:=by field_simp

#print axioms actualReferenceBallisticScalarComparison
end
end ASEPTwoPin
