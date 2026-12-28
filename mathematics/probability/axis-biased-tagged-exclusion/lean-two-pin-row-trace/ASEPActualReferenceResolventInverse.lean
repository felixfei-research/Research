import ASEPActualReferenceResolventUnit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1200000

def actualReferenceResolventInverse (n:ℕ) (lam a:ℝ) (hlam:0<lam) (ha:0≤a):ASEPReferenceEnd:=
  ↑(actualReferenceResolventOperator_isUnit n lam a hlam ha).unit⁻¹

theorem actualReferenceResolventInverse_mul (n:ℕ) (lam a:ℝ) (hlam:0<lam) (ha:0≤a):
    actualReferenceResolventInverse n lam a hlam ha * actualReferenceResolventOperator n lam a=1 :=by
  let h:=actualReferenceResolventOperator_isUnit n lam a hlam ha
  unfold actualReferenceResolventInverse
  change ↑h.unit⁻¹ * actualReferenceResolventOperator n lam a=1
  calc
    _=(↑h.unit⁻¹:ASEPReferenceEnd) * (↑h.unit:ASEPReferenceEnd):=congrArg (fun x:ASEPReferenceEnd=>↑h.unit⁻¹*x) h.unit_spec.symm
    _=1:=Units.inv_mul h.unit

theorem actualReferenceResolvent_mul_inverse (n:ℕ) (lam a:ℝ) (hlam:0<lam) (ha:0≤a):
    actualReferenceResolventOperator n lam a * actualReferenceResolventInverse n lam a hlam ha=1 :=by
  let h:=actualReferenceResolventOperator_isUnit n lam a hlam ha
  unfold actualReferenceResolventInverse
  change actualReferenceResolventOperator n lam a * ↑h.unit⁻¹=1
  calc
    _=(↑h.unit:ASEPReferenceEnd) * (↑h.unit⁻¹:ASEPReferenceEnd):=congrArg (fun x:ASEPReferenceEnd=>x*↑h.unit⁻¹) h.unit_spec.symm
    _=1:=Units.mul_inv h.unit

theorem actualReferenceResolvent_coercive (n:ℕ) (lam a:ℝ) (hlam:0<lam) (ha:0≤a) (f:FiberPairLp):
    lam*‖f‖≤‖actualReferenceResolventOperator n lam a f‖:=by
  let Q:=actualReferenceResolventOperator n lam a
  by_cases hf:f=0
  · subst f; simp [Q]
  have hf0:0<‖f‖:=norm_pos_iff.mpr hf
  have h0:lam*‖f‖^2≤(inner ℂ f (Q f)).re:=by
    unfold Q actualReferenceResolventOperator
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      inner_add_right,inner_smul_right,inner_smul_right]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hself:(inner ℂ f f).re=‖f‖^2:=by
      have h:=congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) f)
      change (inner ℂ f f).re=(((‖f‖:ℝ):ℂ)^2).re at h
      rw [←Complex.ofReal_pow,Complex.ofReal_re] at h
      exact h
    rw [hself]
    linarith [mul_nonneg ha (actualReferenceQ0Operator_positive n f)]
  have h1: (inner ℂ f (Q f)).re≤‖f‖*‖Q f‖:=(Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  apply (le_of_mul_le_mul_left _ hf0)
  nlinarith [h0.trans h1]

theorem actualReferenceResolventInverse_norm (n:ℕ) (lam a:ℝ) (hlam:0<lam) (ha:0≤a):
    ‖actualReferenceResolventInverse n lam a hlam ha‖≤lam⁻¹:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let R:=actualReferenceResolventInverse n lam a hlam ha
  have h:=actualReferenceResolvent_coercive n lam a hlam ha (R f)
  have he:actualReferenceResolventOperator n lam a (R f)=f:=by
    change (actualReferenceResolventOperator n lam a * actualReferenceResolventInverse n lam a hlam ha) f=f
    rw [actualReferenceResolvent_mul_inverse,ContinuousLinearMap.one_apply]
  rw [he] at h
  change ‖R f‖≤lam⁻¹*‖f‖
  rw [inv_mul_eq_div,le_div_iff₀ hlam]
  simpa [mul_comm] using h

-- Exact paper Q0 = half of the directed-mark operator.
def actualReferencePaperResolvent (n:ℕ) (lam t:ℝ):ASEPReferenceEnd:=
  actualReferenceResolventOperator n lam (t/2)

theorem actualReferencePaperResolvent_isUnit (n:ℕ) (lam t:ℝ) (hlam:0<lam) (ht:0≤t):
    IsUnit (actualReferencePaperResolvent n lam t):=
  actualReferenceResolventOperator_isUnit n lam (t/2) hlam (by positivity)

#print axioms actualReferenceResolventInverse_mul
#print axioms actualReferenceResolvent_mul_inverse
#print axioms actualReferenceResolventInverse_norm
#print axioms actualReferencePaperResolvent_isUnit
end
end ASEPTwoPin
