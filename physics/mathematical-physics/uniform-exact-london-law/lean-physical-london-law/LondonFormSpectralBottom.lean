import LondonSelfAdjointSpectralBottom
namespace LondonOperator
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace LinearPMap Topology
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {H V:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
  [NormedAddCommGroup V][InnerProductSpace ℂ V][CompleteSpace V]

def physicalFormValues (J:V→L[ℂ]H):Set ℝ:={r | ∃u:V,‖J u‖=1∧r=‖u‖^2}

lemma physicalFormValues_bddBelow (J:V→L[ℂ]H):BddBelow (physicalFormValues J):=by
  refine ⟨0,?_⟩
  rintro r ⟨u,_,rfl⟩
  positivity

lemma formOperator_rayleigh_read (J:V→L[ℂ]H)(hJ:DenseRange J)(x:(formOperator J hJ).domain):
    let A:=formOperator J hJ
    let u:=ContinuousLinearMap.adjoint J (A x)
    J u=(x:H) ∧ (⟪(x:H),A x⟫_ℂ).re=‖u‖^2 := by
  intro A u
  have hRead:J u=(x:H):=
    (rangeInverse_graph _ _ _ _).1 (A.mem_graph x)
  refine ⟨hRead,?_⟩
  rw [←hRead,←ContinuousLinearMap.adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) u).symm

lemma adjoint_dense_of_embedding_injective (J:V→L[ℂ]H)(hJ:Function.Injective J):
    DenseRange (ContinuousLinearMap.adjoint J):=by
  change Dense (LinearMap.range (ContinuousLinearMap.adjoint J):Set V)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    ContinuousLinearMap.orthogonal_range,ContinuousLinearMap.adjoint_adjoint]
  exact LinearMap.ker_eq_bot.mpr hJ

lemma formLower_unnormalized (J:V→L[ℂ]H)(m:ℝ)(hLower:m∈lowerBounds (physicalFormValues J))(u:V):
    m*‖J u‖^2≤‖u‖^2:=by
  by_cases h:‖J u‖=0
  · rw [h,zero_pow (by norm_num:2≠0),mul_zero];positivity
  · have hp:0<‖J u‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    let v:V:=(↑(‖J u‖⁻¹):ℂ) • u
    have hv:‖J v‖=1:=by
      unfold v;rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
        inv_mul_cancel₀ h]
    have H:m≤‖v‖^2:=hLower ⟨v,hv,rfl⟩
    have hV:‖v‖^2=(‖J u‖^2)⁻¹*‖u‖^2:=by
      unfold v;rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_pow,inv_pow]
    rw [hV] at H
    have H':m≤‖u‖^2/‖J u‖^2:=by
      simpa [mul_comm,div_eq_mul_inv] using H
    exact (le_div_iff₀ (sq_pos_of_pos hp)).mp H'

/-- Representation-theorem variational equality: the actual sharp
spectral lower bound of the associated self-adjoint operator is
the infimum of the positive form on L²-normalized form vectors.
The operator domain is dense in the form norm because adjoint
embedding has dense range for an injective form embedding. -/
theorem formOperator_spectral_bottom (J:V→L[ℂ]H)(hD:DenseRange J)
    (hI:Function.Injective J)(hNonempty:(physicalFormValues J).Nonempty):
    IsGLB (londonRealSpectrum (formOperator J hD)) (sInf (physicalFormValues J)) := by
  let m:=sInf (physicalFormValues J)
  let A:=formOperator J hD
  have hG:IsGLB (physicalFormValues J) m:=isGLB_csInf hNonempty (physicalFormValues_bddBelow J)
  apply real_spectral_bottom_of_sharp_lower A (formOperator_selfadjoint J hD) m
  · intro x
    obtain ⟨hRead,hRay⟩:=formOperator_rayleigh_read J hD x
    rw [hRay,←hRead]
    exact formLower_unnormalized J m hG.1 _
  · intro ε hε
    have hNot:¬ (m+ε) ∈ lowerBounds (physicalFormValues J) := by
      intro h
      have := hG.2 h
      linarith only [hε,this]
    have hNear:∃u:V,‖J u‖=1∧‖u‖^2<m+ε:=by
      by_contra! h
      apply hNot
      rintro q ⟨u,hu,rfl⟩
      exact h u hu
    obtain ⟨u,hu,hq⟩:=hNear
    let O: Set V := {v | 0<‖J v‖ ∧ ‖v‖^2<(m+ε)*‖J v‖^2}
    have hOpen:IsOpen O:= (isOpen_lt continuous_const J.continuous.norm).inter
      (isOpen_lt (continuous_norm.pow 2) (continuous_const.mul (J.continuous.norm.pow 2)))
    have huO:u∈O:=by
      change 0<‖J u‖ ∧ ‖u‖^2<(m+ε)*‖J u‖^2
      rw [hu,one_pow,mul_one];exact ⟨zero_lt_one,hq⟩
    obtain ⟨δ,hδ,hBall⟩:=Metric.isOpen_iff.mp hOpen u huO
    obtain ⟨y,hy⟩:=Metric.denseRange_iff.mp (adjoint_dense_of_embedding_injective J hI) u δ hδ
    let z:=ContinuousLinearMap.adjoint J y
    have hz:z∈O:=hBall (by rw [Metric.mem_ball,dist_comm];exact hy)
    change 0<‖J z‖ ∧ ‖z‖^2<(m+ε)*‖J z‖^2 at hz
    let w:A.domain:=⟨J z,⟨y,rfl⟩⟩
    have hw:(w:H)=J z:=rfl
    have hRead:formResolvent J (A w)=(w:H):=rangeInverse_read _ _ w
    have hAw:A w=y:=(formResolvent_injective J hD) (hRead.trans (by rfl))
    have hRay:(⟪(w:H),A w⟫_ℂ).re=‖z‖^2:=by
      rw [hw,hAw,←ContinuousLinearMap.adjoint_inner_right]
      exact (norm_sq_eq_re_inner (𝕜:=ℂ) z).symm
    let a:ℝ:=‖J z‖⁻¹
    let v:A.domain:=(a:ℂ)•w
    have ha:0<a:=inv_pos.mpr hz.1
    have hv:‖(v:H)‖=1:=by
      unfold v;rw [Submodule.coe_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,hw]
      unfold a;exact inv_mul_cancel₀ hz.1.ne'
    have hqv:(⟪(v:H),A v⟫_ℂ).re=a^2*‖z‖^2:=by
      unfold v
      rw [Submodule.coe_smul]
      change (⟪(a:ℂ)•(w:H),A.toFun ((a:ℂ)•w)⟫_ℂ).re=_
      rw [A.toFun.map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      change a*(a*(⟪(w:H),A w⟫_ℂ).re)=_
      rw [hRay]
      ring
    refine ⟨v,hv,?_⟩
    rw [hqv]
    unfold a
    rw [inv_pow,mul_comm,←div_eq_mul_inv]
    exact (div_lt_iff₀ (sq_pos_of_pos hz.1)).2 hz.2

#print axioms formOperator_spectral_bottom
end
end LondonOperator
