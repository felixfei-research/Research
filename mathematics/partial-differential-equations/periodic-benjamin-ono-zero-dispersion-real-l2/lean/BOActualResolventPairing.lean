import BOActualAllNonrealResolvent

/-! Actual inverse equations and symmetry already imply conjugate
adjoint reflection, positive imaginary diagonal, nonzero weak-limit
denominator for a common unit domain vector with bounded A_j h,
and the high imaginary estimate (3). No spectral measure
representation is needed for these parts of the original proof. -/
set_option maxHeartbeats 2400000
noncomputable section
open Complex ContinuousLinearMap Filter Topology
open scoped ComplexConjugate
namespace BOActual
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem actual_domain_resolvent_reflection (D:Submodule ℂ H) (A:D→ₗ[ℂ]H)
    (hSym:∀ f g:D,inner ℂ (A f) (g:H)=inner ℂ (f:H) (A g)) (z:ℂ)
    (R:ActualDomainResolvent D A z) (Q:ActualDomainResolvent D A (conj z)):
    R.op.adjoint=Q.op := by
  ext y
  apply ext_inner_right ℂ
  intro x
  rw [R.op.adjoint_inner_left]
  let f:D:=⟨R.op x,R.dom x⟩
  let g:D:=⟨Q.op y,Q.dom y⟩
  calc
    inner ℂ y (R.op x)=inner ℂ (A g-conj z • (g:H)) (f:H):=by
      change inner ℂ y (R.op x)=inner ℂ (A ⟨Q.op y,Q.dom y⟩-conj z • Q.op y) (f:H)
      rw [Q.right]
    _=inner ℂ (g:H) (A f-z • (f:H)):=by
      rw [inner_sub_left,inner_smul_left,hSym g f,Complex.conj_conj,inner_sub_right,inner_smul_right]
    _=inner ℂ (Q.op y) x:=by
      change inner ℂ (g:H) (A ⟨R.op x,R.dom x⟩-z • R.op x)=_
      rw [R.right]

theorem actual_domain_resolvent_diagonal_im (D:Submodule ℂ H) (A:D→ₗ[ℂ]H)
    (hSym:∀ f g:D,inner ℂ (A f) (g:H)=inner ℂ (f:H) (A g)) (z:ℂ)
    (R:ActualDomainResolvent D A z) (h:H):
    (actualPair (R.op h) h).im=z.im*‖R.op h‖^2 := by
  let f:D:=⟨R.op h,R.dom h⟩
  have h0:conj (inner ℂ (A f) (f:H))=inner ℂ (A f) (f:H):=by
    rw [inner_conj_symm,←hSym f f]
  have hI:(inner ℂ (A f) (f:H)).im=0:=by
    have e:=congrArg Complex.im h0
    rw [Complex.conj_im] at e
    linarith
  have he:actualPair (R.op h) h=inner ℂ (A f-z • (f:H)) (f:H):=by
    change inner ℂ h (R.op h)=inner ℂ (A ⟨R.op h,R.dom h⟩-z • R.op h) (f:H)
    rw [R.right]
  rw [he,inner_sub_left,inner_smul_left,Complex.sub_im,hI,inner_self_eq_norm_sq_to_K]
  simp [f,Complex.mul_im,pow_two]

theorem actual_domain_resolvent_unit_core_lower (D:Submodule ℂ H) (A:D→ₗ[ℂ]H)
    (hSym:∀ f g:D,inner ℂ (A f) (g:H)=inner ℂ (f:H) (A g)) (z:ℂ) (hv:0<z.im)
    (R:ActualDomainResolvent D A z) (h:D) (hn:‖(h:H)‖=1) (C:ℝ) (hC:0≤C) (hA:‖A h‖≤C):
    z.im/(C+‖z‖)^2≤(actualPair (R.op h) h).im := by
  let f:D:=⟨R.op h,R.dom h⟩
  have he:inner ℂ (A h-conj z • (h:H)) (f:H)=1:=by
    rw [inner_sub_left,inner_smul_left,hSym h f,Complex.conj_conj,←inner_smul_right,←inner_sub_right]
    change inner ℂ (h:H) (A ⟨R.op h,R.dom h⟩-z • R.op h)=_
    rw [R.right,inner_self_eq_norm_sq_to_K,hn]
    norm_num
  have hNorm:‖A h-conj z • (h:H)‖≤C+‖z‖:=by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Complex.norm_conj,hn,mul_one]
    exact add_le_add_right hA _
  have hProd:1≤(C+‖z‖)*‖R.op h‖:=by
    have hCS:=norm_inner_le_norm (𝕜:=ℂ) (A h-conj z • (h:H)) (f:H)
    rw [he,norm_one] at hCS
    exact hCS.trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
  have hz:z≠0:=by intro h;rw [h,Complex.zero_im] at hv;exact lt_irrefl _ hv
  have hPos:0<C+‖z‖:=add_pos_of_nonneg_of_pos hC (norm_pos_iff.mpr hz)
  have hp:1/(C+‖z‖)≤‖R.op h‖:=(div_le_iff₀ hPos).mpr (by simpa only [mul_comm] using hProd)
  have hs:=pow_le_pow_left₀ (by positivity : 0≤1/(C+‖z‖)) hp 2
  rw [actual_domain_resolvent_diagonal_im D A hSym z R]
  calc
    _=z.im*(1/(C+‖z‖))^2:=by field_simp <;> ring
    _≤_:=mul_le_mul_of_nonneg_left hs hv.le

theorem actual_domain_resolvent_core_high_error (D:Submodule ℂ H) (A:D→ₗ[ℂ]H)
    (hSym:∀ f g:D,inner ℂ (A f) (g:H)=inner ℂ (f:H) (A g)) (Y:ℝ) (hY:0<Y)
    (R:ActualDomainResolvent D A ((Y:ℂ)*I)) (h:D) (hn:‖(h:H)‖=1):
    ‖1+(Y:ℂ)*I*actualPair (R.op h) h‖≤‖A h‖/Y := by
  let z:ℂ:=(Y:ℂ)*I
  have hz:z.im≠0:=by simpa [z] using hY.ne'
  have hR:‖R.op‖≤1/Y:=by
    simpa [z,abs_of_pos hY] using actual_symmetric_resolvent_opNorm D A hSym z hz R
  have e:=R.left h
  change R.op (A h-z • (h:H))=h at e
  rw [map_sub,map_smul] at e
  have he:R.op (A h)=(h:H)+z • R.op h:=eq_add_of_sub_eq e
  have hPair:actualPair (R.op (A h)) h=1+z*actualPair (R.op h) h:=by
    rw [he]
    unfold actualPair
    rw [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]
    norm_num
  change ‖1+z*actualPair (R.op h) h‖≤_
  rw [←hPair]
  calc
    _≤‖(h:H)‖*‖R.op (A h)‖:=norm_inner_le_norm (𝕜:=ℂ) _ _
    _=‖R.op (A h)‖:=by rw [hn,one_mul]
    _≤‖R.op‖*‖A h‖:=R.op.le_opNorm _
    _≤(1/Y)*‖A h‖:=mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    _=_:=by ring

theorem actual_common_domain_weak_limit_diagonal_nonzero {ι:Type*} (l:Filter ι) [NeBot l]
    (D:Submodule ℂ H) (A:ι→D→ₗ[ℂ]H)
    (hSym:∀ j (f g:D),inner ℂ (A j f) (g:H)=inner ℂ (f:H) (A j g))
    (z:ℂ) (hv:0<z.im) (R:∀ j,ActualDomainResolvent D (A j) z)
    (h:D) (hn:‖(h:H)‖=1) (C:ℝ) (hC:0≤C) (hA:∀ j,‖A j h‖≤C)
    (m:ℂ) (hT:Tendsto (fun j=>actualPair ((R j).op h) h) l (𝓝 m)):
    m≠0 := by
  have hL:Tendsto (fun j=>(actualPair ((R j).op h) h).im) l (𝓝 m.im):=
    (Complex.continuous_im.tendsto m).comp hT
  have hB:z.im/(C+‖z‖)^2≤m.im:=ge_of_tendsto hL
    (Filter.Eventually.of_forall fun j=>actual_domain_resolvent_unit_core_lower D (A j) (hSym j) z hv (R j) h hn C hC (hA j))
  have hz:z≠0:=by intro e;rw [e,Complex.zero_im] at hv;exact lt_irrefl _ hv
  have hp:0<z.im/(C+‖z‖)^2:=by
    exact div_pos hv (sq_pos_of_pos (add_pos_of_nonneg_of_pos hC (norm_pos_iff.mpr hz)))
  intro hm
  rw [hm,Complex.zero_im] at hB
  exact hp.not_ge hB

#print axioms BOActual.actual_domain_resolvent_reflection
#print axioms BOActual.actual_domain_resolvent_diagonal_im
#print axioms BOActual.actual_domain_resolvent_unit_core_lower
#print axioms BOActual.actual_domain_resolvent_core_high_error
#print axioms BOActual.actual_common_domain_weak_limit_diagonal_nonzero
end BOActual
