import ASEPActualReferenceResolventInverse
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualReferenceResolventForm (n:ℕ) (lam a:ℝ) (f g:FiberPairLp):ℝ:=
  (inner ℂ f (actualReferenceResolventOperator n lam a g)).re

theorem actualReferenceResolventForm_eq (n:ℕ) (lam a:ℝ) (f g:FiberPairLp):
    actualReferenceResolventForm n lam a f g=lam*(inner ℂ f g).re+a*(inner ℂ f (actualReferenceQ0Operator n g)).re:=by
  unfold actualReferenceResolventForm actualReferenceResolventOperator
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    inner_add_right,inner_smul_right,inner_smul_right]
  simp [Complex.mul_re]

theorem actualReferenceResolventForm_symm (n:ℕ) (lam a:ℝ) (f g:FiberPairLp):
    actualReferenceResolventForm n lam a f g=actualReferenceResolventForm n lam a g f:=by
  rw [actualReferenceResolventForm_eq,actualReferenceResolventForm_eq]
  have h1:=congrArg Complex.re (inner_conj_symm (𝕜:=ℂ) f g)
  have h2:=congrArg Complex.re (actualReferenceQ0Inner_selfadjoint n f g)
  change (star (inner ℂ g f)).re=(inner ℂ f g).re at h1
  change (inner ℂ f (actualReferenceQ0Operator n g)).re=(star (inner ℂ g (actualReferenceQ0Operator n f))).re at h2
  simp only [Complex.star_def,Complex.conj_re] at h1 h2
  rw [←h1,h2]

theorem actualReferenceResolventForm_diag (n:ℕ) (lam a:ℝ) (f:FiberPairLp):
    actualReferenceResolventForm n lam a f f=lam*‖f‖^2+a*(inner ℂ f (actualReferenceQ0Operator n f)).re:=by
  rw [actualReferenceResolventForm_eq]
  have h:=congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) f)
  change (inner ℂ f f).re=(((‖f‖:ℝ):ℂ)^2).re at h
  rw [←Complex.ofReal_pow,Complex.ofReal_re] at h
  rw [h]

theorem actualReferenceResolventForm_nonneg (n:ℕ) (lam a:ℝ) (hlam:0≤lam) (ha:0≤a) (f:FiberPairLp):
    0≤actualReferenceResolventForm n lam a f f:=by
  rw [actualReferenceResolventForm_diag]
  exact add_nonneg (mul_nonneg hlam (sq_nonneg _)) (mul_nonneg ha (actualReferenceQ0Operator_positive n f))

theorem actualReferenceResolventForm_sub_smul (n:ℕ) (lam a t:ℝ) (f g:FiberPairLp):
    actualReferenceResolventForm n lam a (f-(t:ℂ) • g) (f-(t:ℂ) • g)=
      actualReferenceResolventForm n lam a f f-2*t*actualReferenceResolventForm n lam a f g+
      t^2*actualReferenceResolventForm n lam a g g:=by
  let S:=actualReferenceResolventOperator n lam a
  have h:=actualReferenceResolventForm_symm n lam a g f
  change (inner ℂ g (S f)).re=(inner ℂ f (S g)).re at h
  change (inner ℂ (f-(t:ℂ) • g) (S (f-(t:ℂ) • g))).re=
    (inner ℂ f (S f)).re-2*t*(inner ℂ f (S g)).re+t^2*(inner ℂ g (S g)).re
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right]
  simp only [Complex.sub_re,Complex.mul_re,Complex.conj_ofReal,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [h]
  ring

#print axioms actualReferenceResolventForm_sub_smul
#print axioms actualReferenceResolventForm_nonneg
end
end ASEPTwoPin
