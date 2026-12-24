import BOActualPositiveRegulatorHighResolvent

/-! Actual domain resolvent of any symmetric complex Hilbert operator.
A resolvent at one nonreal point has the exact imaginary bound
and extends by a genuine Neumann inverse to every sufficiently
nearby parameter, with the same actual linear domain. -/
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Complex ContinuousLinearMap
open scoped ComplexConjugate
namespace BOActual
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure ActualDomainResolvent (D:Submodule ℂ H) (A:D→ₗ[ℂ]H) (z:ℂ) where
  op:H→L[ℂ]H
  dom:∀ x,op x∈D
  right:∀ x,A ⟨op x,dom x⟩-z • op x=x
  left:∀ y:D,op (A y-z • (y:H))=y

theorem actual_symmetric_imaginary_lower (D:Submodule ℂ H) (A:D→ₗ[ℂ]H)
    (hSym:∀ f g:D,inner ℂ (A f) (g:H)=inner ℂ (f:H) (A g)) (z:ℂ) (f:D):
    |z.im| * ‖(f:H)‖≤‖A f-z • (f:H)‖ := by
  have h0:conj (inner ℂ (f:H) (A f))=inner ℂ (f:H) (A f):=by
    rw [inner_conj_symm,hSym f f]
  have him:(inner ℂ (f:H) (A f)).im=0:=by
    have h:=congrArg Complex.im h0
    rw [Complex.conj_im] at h
    linarith
  have hI:(inner ℂ (f:H) (A f-z • (f:H))).im= -z.im*‖(f:H)‖^2:=by
    rw [inner_sub_right,Complex.sub_im,him,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_im,pow_two]
  have hBound:=Complex.abs_im_le_norm (inner ℂ (f:H) (A f-z • (f:H)))
  rw [hI,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ‖(f:H)‖)] at hBound
  have hCS:=norm_inner_le_norm (𝕜:=ℂ) (f:H) (A f-z • (f:H))
  have h: |z.im| * ‖(f:H)‖^2≤‖(f:H)‖*‖A f-z • (f:H)‖:=hBound.trans hCS
  by_cases hf:‖(f:H)‖=0
  · rw [hf,mul_zero]
    exact norm_nonneg _
  · have hp:0<‖(f:H)‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf)
    by_contra hn
    have hlt:=mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp
    nlinarith only [h,hlt]

theorem actual_symmetric_resolvent_opNorm (D:Submodule ℂ H) (A:D→ₗ[ℂ]H)
    (hSym:∀ f g:D,inner ℂ (A f) (g:H)=inner ℂ (f:H) (A g)) (z:ℂ) (hz:z.im≠0)
    (R:ActualDomainResolvent D A z):
    ‖R.op‖≤1/|z.im| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h:=actual_symmetric_imaginary_lower D A hSym z ⟨R.op x,R.dom x⟩
  rw [R.right] at h
  rw [one_div,inv_mul_eq_div]
  apply (le_div_iff₀ (abs_pos.mpr hz)).mpr
  simpa only [mul_comm] using h

theorem actual_domain_resolvent_shift_exists
    (D:Submodule ℂ H) (A:D→ₗ[ℂ]H) (z w:ℂ)
    (R:ActualDomainResolvent D A z) (hStep:‖w-z‖*‖R.op‖<1):
    Nonempty (ActualDomainResolvent D A w) := by
  let K:H→L[ℂ]H:=(w-z) • R.op
  let W:H→L[ℂ]H:=1-K
  have hW:IsUnit W:=isUnit_one_sub_of_norm_lt_one (x:=K) (by simpa only [K,norm_smul] using hStep)
  let V:=Ring.inverse W
  let Q:=R.op*V
  have hvw:V*W=1:=Ring.inverse_mul_cancel W hW
  have hwv:W*V=1:=Ring.mul_inverse_cancel W hW
  have hdom:∀ x,Q x∈D:=fun x=>R.dom (V x)
  refine ⟨⟨Q,hdom,?_,?_⟩⟩
  · intro x
    have h0:=R.right (V x)
    have hEq:A ⟨Q x,hdom x⟩-w • Q x=W (V x):=by
      change A ⟨R.op (V x),R.dom (V x)⟩-w • R.op (V x)=V x-(w-z) • R.op (V x)
      calc
        _=(A ⟨R.op (V x),R.dom (V x)⟩-z • R.op (V x))-(w-z) • R.op (V x):=by rw [sub_smul];abel
        _=_:=by rw [h0]
    rw [hEq]
    exact congrArg (fun f:H→L[ℂ]H=>f x) hwv
  · intro y
    let u:=A y-z • (y:H)
    have he:R.op u=y:=R.left y
    have hEq:A y-w • (y:H)=W u:=by
      change A y-w • (y:H)=u-(w-z) • R.op u
      rw [he,sub_smul]
      unfold u
      abel
    rw [hEq]
    change R.op (V (W u))=y
    have h:=congrArg (fun f:H→L[ℂ]H=>f u) hvw
    change V (W u)=u at h
    rw [h,he]

theorem actual_symmetric_resolvent_step
    (D:Submodule ℂ H) (A:D→ₗ[ℂ]H)
    (hSym:∀ f g:D,inner ℂ (A f) (g:H)=inner ℂ (f:H) (A g))
    (z w:ℂ) (hz:z.im≠0) (R:ActualDomainResolvent D A z)
    (hStep:‖w-z‖ < |z.im|):
    Nonempty (ActualDomainResolvent D A w) := by
  apply actual_domain_resolvent_shift_exists D A z w R
  calc
    _≤‖w-z‖*(1/|z.im|):=mul_le_mul_of_nonneg_left (actual_symmetric_resolvent_opNorm D A hSym z hz R) (norm_nonneg _)
    _<1:=by
      rw [mul_one_div]
      exact (div_lt_one (abs_pos.mpr hz)).mpr hStep

#print axioms BOActual.actual_symmetric_imaginary_lower
#print axioms BOActual.actual_symmetric_resolvent_opNorm
#print axioms BOActual.actual_domain_resolvent_shift_exists
#print axioms BOActual.actual_symmetric_resolvent_step
end BOActual
