import ASEPActualPalmFiniteDegreeGeneratorCLM
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualAccretiveShift {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (L:E→L[ℂ] E) (lam:ℝ):E→L[ℂ] E:=
  (lam:ℂ) • ContinuousLinearMap.id ℂ E-L

theorem actualAccretiveShiftCoercive {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L:E→L[ℂ] E) (hL:∀x,(inner ℂ x (L x)).re≤0) (lam:ℝ) (hlam:0<lam) (x:E):
    lam*‖x‖≤‖actualAccretiveShift L lam x‖:=by
  let A:=actualAccretiveShift L lam
  have hQ:lam*‖x‖^2≤(inner ℂ x (A x)).re:=by
    change _≤(inner ℂ x ((lam:ℂ) • x-L x)).re
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change _≤((lam:ℂ)*((‖x‖:ℝ):ℂ)^2-inner ℂ x (L x)).re
    rw [←Complex.ofReal_pow]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith [hL x]
  have h:=hQ.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm x (A x)))
  by_cases hx:‖x‖=0
  · simp [hx]
  · apply (le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)))
    calc
      (lam*‖x‖)*‖x‖=lam*‖x‖^2:=by ring
      _≤‖x‖*‖A x‖:=h
      _=_:=mul_comm _ _

theorem actualAccretiveShiftSurjective {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L:E→L[ℂ] E) (hL:∀x,(inner ℂ x (L x)).re≤0) (lam:ℝ) (hlam:0<lam):
    Function.Surjective (actualAccretiveShift L lam):=by
  let A:=actualAccretiveShift L lam
  have hCoercive:=actualAccretiveShiftCoercive L hL lam hlam
  have hAnti:AntilipschitzWith (⟨lam⁻¹,inv_nonneg.mpr hlam.le⟩:NNReal) A:=by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    change ‖x-y‖≤lam⁻¹*‖A (x-y)‖
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hlam).mpr (by rw [mul_comm];exact hCoercive (x-y))
  let R:=LinearMap.range A.toLinearMap
  have hClosed:IsClosed (R:Set E):=hAnti.isClosed_range A.uniformContinuous
  haveI:CompleteSpace R:=hClosed.completeSpace_coe
  have hR:Rᗮ=⊥:=by
    apply le_antisymm _ bot_le
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have h:=hv (A v) (LinearMap.mem_range.mpr ⟨v,rfl⟩)
    have hinner:inner ℂ v (A v)=0:=by rw [←inner_conj_symm,h];simp
    have hQ:lam*‖v‖^2≤(inner ℂ v (A v)).re:=by
      change _≤(inner ℂ v ((lam:ℂ) • v-L v)).re
      rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
      change _≤((lam:ℂ)*((‖v‖:ℝ):ℂ)^2-inner ℂ v (L v)).re
      rw [←Complex.ofReal_pow]
      simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      linarith [hL v]
    rw [hinner,Complex.zero_re] at hQ
    have hv0:‖v‖=0:=by
      by_contra hn
      have hpos:=mul_pos hlam (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)))
      linarith
    simpa only [norm_eq_zero.mp hv0] using (Submodule.zero_mem (⊥:Submodule ℂ E))
  have hTop:R=⊤:=Submodule.orthogonal_eq_bot_iff.mp hR
  intro y
  have hy:y∈R:=by rw [hTop];exact Submodule.mem_top
  exact LinearMap.mem_range.mp hy

def actualPalmCompressedGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (K:Submodule ℂ GlobalCloudL2) [CompleteSpace K]
    (hK:∀f:K,actualDegreeAtMost m f.1):K→L[ℂ] K:=
  K.subtypeL.adjoint.comp (actualPalmFiniteDegreeGeneratorCLM ρ hρ hρ1 p hp hpos m K hK)

theorem actualPalmCompressedGeneratorPairExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (K:Submodule ℂ GlobalCloudL2) [CompleteSpace K]
    (hK:∀f:K,actualDegreeAtMost m f.1) (f g:K):
    inner ℂ g (actualPalmCompressedGenerator ρ hρ hρ1 p hp hpos m K hK f)=
      inner ℂ g.1 (actualPalmFiniteDegreeGeneratorCLM ρ hρ hρ1 p hp hpos m K hK f):=by
  unfold actualPalmCompressedGenerator
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem actualPalmCompressedResolventExists (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (K:Submodule ℂ GlobalCloudL2) [CompleteSpace K]
    (hK:∀f:K,actualDegreeAtMost m f.1) (lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2):
    ∃ u:K,actualAccretiveShift (actualPalmCompressedGenerator ρ hρ hρ1 p hp hpos m K hK) lam u=K.subtypeL.adjoint f ∧
      ∀g:K,(lam:ℂ)*inner ℂ g.1 u.1-inner ℂ g.1 (actualPalmFiniteDegreeGeneratorCLM ρ hρ hρ1 p hp hpos m K hK u)=inner ℂ g.1 f:=by
  let L:=actualPalmCompressedGenerator ρ hρ hρ1 p hp hpos m K hK
  have hL:∀x,(inner ℂ x (L x)).re≤0:=by
    intro x
    unfold L
    rw [actualPalmCompressedGeneratorPairExact]
    have h:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos _
      (actualPalmDegreeGraphClosedSubset ρ p m (actualPalmFiniteDegreeGeneratorCLMGraph ρ hρ hρ1 p hp hpos m K hK x))
    exact neg_nonneg.mp h
  obtain ⟨u,hu⟩:=actualAccretiveShiftSurjective L hL lam hlam (K.subtypeL.adjoint f)
  refine ⟨u,hu,?_⟩
  intro g
  have h:=congrArg (fun z:K=>inner ℂ g z) hu
  change inner ℂ g ((lam:ℂ) • u-L u)=inner ℂ g (K.subtypeL.adjoint f) at h
  rw [inner_sub_right,inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right] at h
  dsimp only [L] at h
  rw [actualPalmCompressedGeneratorPairExact] at h
  exact h

#print axioms actualAccretiveShiftCoercive
#print axioms actualAccretiveShiftSurjective
#print axioms actualPalmCompressedGeneratorPairExact
#print axioms actualPalmCompressedResolventExists
end
end ASEPTwoPin
