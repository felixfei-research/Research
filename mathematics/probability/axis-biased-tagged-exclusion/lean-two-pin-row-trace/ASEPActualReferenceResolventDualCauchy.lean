import ASEPActualReferenceResolventForm
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualReferenceResolventFormCauchy_positive (n:ℕ) (lam a:ℝ) (hlam:0≤lam) (ha:0≤a)
    (f g:FiberPairLp) (hg:0<actualReferenceResolventForm n lam a g g):
    (actualReferenceResolventForm n lam a f g)^2≤
      actualReferenceResolventForm n lam a f f*actualReferenceResolventForm n lam a g g:=by
  let B:=actualReferenceResolventForm n lam a f g
  let C:=actualReferenceResolventForm n lam a g g
  let t:=B/C
  have h:=actualReferenceResolventForm_nonneg n lam a hlam ha (f-(t:ℂ) • g)
  rw [actualReferenceResolventForm_sub_smul] at h
  change 0≤actualReferenceResolventForm n lam a f f-2*t*B+t^2*C at h
  have hh:t*C=B:=div_mul_cancel₀ _ (ne_of_gt hg)
  have hmul:=mul_nonneg h (le_of_lt hg)
  change 0≤(actualReferenceResolventForm n lam a f f-2*t*B+t^2*C)*C at hmul
  have he:(actualReferenceResolventForm n lam a f f-2*t*B+t^2*C)*C=
    actualReferenceResolventForm n lam a f f*C-B^2:=by
    calc
      _=actualReferenceResolventForm n lam a f f*C-2*(t*C)*B+(t*C)^2:=by ring
      _=_:=by rw [hh];ring
  rw [he] at hmul
  linarith

theorem actualReferenceResolventDualCauchy (n:ℕ) (lam a:ℝ) (hlam:0<lam) (ha:0≤a) (f:FiberPairLp):
    ‖f‖^4≤actualReferenceResolventForm n lam a f f*
      (inner ℂ f (actualReferenceResolventInverse n lam a hlam ha f)).re:=by
  let g:=actualReferenceResolventInverse n lam a hlam ha f
  have he:actualReferenceResolventOperator n lam a g=f:=by
    change (actualReferenceResolventOperator n lam a*actualReferenceResolventInverse n lam a hlam ha) f=f
    rw [actualReferenceResolvent_mul_inverse,ContinuousLinearMap.one_apply]
  by_cases hf:f=0
  · simp [hf,actualReferenceResolventForm]
  have hg:g≠0:=by intro h;rw [h,map_zero] at he;exact hf he.symm
  have hgp:0<actualReferenceResolventForm n lam a g g:=by
    rw [actualReferenceResolventForm_diag]
    apply add_pos_of_pos_of_nonneg (mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hg)))
    exact mul_nonneg ha (actualReferenceQ0Operator_positive n g)
  have h:=actualReferenceResolventFormCauchy_positive n lam a hlam.le ha f g hgp
  have hff:actualReferenceResolventForm n lam a f g=‖f‖^2:=by
    unfold actualReferenceResolventForm
    rw [he]
    have hx:=congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) f)
    change (inner ℂ f f).re=(((‖f‖:ℝ):ℂ)^2).re at hx
    rw [←Complex.ofReal_pow,Complex.ofReal_re] at hx
    exact hx
  have hgg:actualReferenceResolventForm n lam a g g=(inner ℂ f g).re:=by
    unfold actualReferenceResolventForm
    rw [he]
    have h' := congrArg Complex.re (inner_conj_symm (𝕜:=ℂ) g f)
    change (star (inner ℂ f g)).re=(inner ℂ g f).re at h'
    simpa only [Complex.star_def,Complex.conj_re] using h'.symm
  rw [hff,hgg] at h
  change ‖f‖^4≤actualReferenceResolventForm n lam a f f*(inner ℂ f g).re
  convert h using 1 <;> ring

#print axioms actualReferenceResolventDualCauchy
end
end ASEPTwoPin
