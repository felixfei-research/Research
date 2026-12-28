import ASEPActualCommonPinGraphAbsorption
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

theorem actualReferenceFiberMassCauchy (n:ℕ) (hn:0<n)
    (χ:(Fin 2→ℤ)→ℂ) (f g:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hg:actualFiberCovariant χ g) (hχ:∀p,‖χ p‖=1)
    (hfM:actualFiberMass n f≠⊤) (hfE:actualFiberEnergy n f≠⊤)
    (hgM:actualFiberMass n g≠⊤) (hgE:actualFiberEnergy n g≠⊤):
    (actualReferenceFiberMassInner n f g).re≤
      Real.sqrt (actualFiberMass n f).toReal*Real.sqrt (actualFiberMass n g).toReal:=by
  let F:=actualReferenceFiberPacked n 1 0 f hfM hfE
  let G:=actualReferenceFiberPacked n 1 0 g hgM hgE
  have he:inner ℂ F G=actualReferenceFiberMassInner n f g:=by
    rw [actualReferenceFiberPackedInner_eq n hn 1 0 (by positivity) (by positivity) χ f g hf hg hχ hfM hfE hgM hgE]
    simp [actualReferenceFiberResolventInner]
  have hF:‖F‖=Real.sqrt (actualFiberMass n f).toReal:=by
    have h:=actualReferenceFiberPackedNorm_sq n 1 0 (by positivity) (by positivity) f hfM hfE
    simp at h
    rw [←h,Real.sqrt_sq (norm_nonneg _)]
  have hG:‖G‖=Real.sqrt (actualFiberMass n g).toReal:=by
    have h:=actualReferenceFiberPackedNorm_sq n 1 0 (by positivity) (by positivity) g hgM hgE
    simp at h
    rw [←h,Real.sqrt_sq (norm_nonneg _)]
  have h:‖inner ℂ F G‖≤‖F‖*‖G‖:=norm_inner_le_norm F G
  rw [he,hF,hG] at h
  exact (Complex.re_le_norm _).trans h

theorem actualReferencePhysicalDualRadiusBound (n:ℕ) (hn:0<n) (lam t:ℝ)
    (hlam:0<lam) (ht:1≤t) (u:FiberPairLp):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    ∀ᵐ z:UnitTorus2 ∂volume,
      (physicalMomentumRadius z)^2*actualReferenceFiberAuxEnergy n lam t (g z)≤
      (2*Real.pi^2*(n:ℝ)/t)*(actualFiberMass n (f z)).toReal:=by
  intro inv f g
  filter_upwards [actualReferenceSpectrum_finite n hn u,actualReferenceSpectrum_finite n hn inv,
    actualReferencePhysicalDualEnergy n hn lam t hlam ht u] with z hf hg hdual
  let χ:=fun p:Fin 2→ℤ=>mFourier (-p) z
  let M:=(actualFiberMass n (f z)).toReal
  let N:=(actualFiberMass n (g z)).toReal
  let B:=actualReferenceFiberAuxEnergy n lam t (g z)
  let R:=physicalMomentumRadius z
  have hM:0≤M:=ENNReal.toReal_nonneg
  have hN:0≤N:=ENNReal.toReal_nonneg
  have hB:0≤B:=by unfold B actualReferenceFiberAuxEnergy;positivity
  have hc:=actualReferenceFiberMassCauchy n hn χ (g z) (f z)
    (actualReferenceSpectrum_covariant n hn inv (actualReferenceVecL2 inv) z)
    (actualReferenceSpectrum_covariant n hn u (actualReferenceVecL2 u) z)
    (fun p=>mFourier_point_norm (-p) z) hg.1 hg.2 hf.1 hf.2
  rw [hdual] at hc
  change B≤Real.sqrt N*Real.sqrt M at hc
  have hsq:B^2≤N*M:=by
    have h: B^2≤(Real.sqrt N*Real.sqrt M)^2:=(sq_le_sq₀ hB (by positivity)).2 hc
    simpa only [mul_pow,Real.sq_sqrt hN,Real.sq_sqrt hM] using h
  have hgap:=actualReferencePhysicalMomentumGap n hn inv z
  have hr:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) (by finiteness)) hg.2) hgap
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_natCast] at hr
  change 4/Real.pi^2*R^2*N≤2*(n:ℝ)*(actualFiberEnergy n (g z)).toReal at hr
  have haux:(t/(2*Real.pi^2*(n:ℝ)))*R^2*N≤B:=by
    have h:=mul_le_mul_of_nonneg_left hr (show 0≤t/(8*(n:ℝ)) by positivity)
    have hn0:0<(n:ℝ):=by exact_mod_cast hn
    have he: t/(8*(n:ℝ))*(4/Real.pi^2*R^2*N)=t/(2*Real.pi^2*(n:ℝ))*R^2*N:=by field_simp;ring
    rw [he,show t/(8*(n:ℝ))*(2*(n:ℝ)*(actualFiberEnergy n (g z)).toReal)=t/4*(actualFiberEnergy n (g z)).toReal by field_simp;ring] at h
    unfold B actualReferenceFiberAuxEnergy
    exact h.trans (le_add_of_nonneg_left (by positivity))
  change R^2*B≤(2*Real.pi^2*(n:ℝ)/t)*M
  by_cases hzero:N=0
  · rw [hzero,zero_mul] at hsq
    have hb0:B=0:=by nlinarith
    rw [hb0,mul_zero]; positivity
  · have hNp:0<N:=lt_of_le_of_ne hN (Ne.symm hzero)
    have h:=mul_le_mul_of_nonneg_right haux hB
    have h2:=mul_le_mul_of_nonneg_left hsq (by norm_num:0≤(1:ℝ))
    have hh: (t/(2*Real.pi^2*(n:ℝ)))*R^2*B≤M:=by
      apply (le_of_mul_le_mul_right _ hNp)
      nlinarith
    have hp:0<2*Real.pi^2*(n:ℝ):=by positivity
    rw [show 2*Real.pi^2*(n:ℝ)/t*M=(2*Real.pi^2*(n:ℝ)*M)/t by ring]
    apply (le_div_iff₀ (by positivity:0<t)).2
    have h3:=mul_le_mul_of_nonneg_left hh hp.le
    field_simp at h3 ⊢
    nlinarith

#print axioms actualReferenceFiberMassCauchy
#print axioms actualReferencePhysicalDualRadiusBound
end
end ASEPTwoPin
