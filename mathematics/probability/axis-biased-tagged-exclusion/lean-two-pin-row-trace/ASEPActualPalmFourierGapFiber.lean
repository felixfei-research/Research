import ASEPActualPalmFourierGapResolvent
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualTorusBallSpectrumZeroIff (δ:ℝ) (u:TorusL2):
    ballSpectrum δ u=0↔∀ᵐ z:UnitTorus2 ∂volume,z∈actualMomentumBall δ→u z=0:=by
  constructor
  · intro h
    filter_upwards [ballSpectrum_ae δ u, (Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure UnitTorus2)))] with z hz h0 hzB
    rw [h,h0,Set.indicator_of_mem hzB] at hz
    exact hz.symm
  · intro h
    apply Lp.ext
    filter_upwards [ballSpectrum_ae δ u,h,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure UnitTorus2))] with z hz hz' h0
    rw [hz,h0]
    by_cases hB:z∈actualMomentumBall δ
    · rw [Set.indicator_of_mem hB,hz' hB]
      rfl
    · rw [Set.indicator_of_notMem hB]
      rfl

theorem actualReferenceFiberGapIff (n:ℕ) (hn:0<n) (δ:ℝ) (f:GlobalCloudL2):
    (∀A:JointDegreeRep n,ballSpectrum δ (jointMomentumSpectrum (physicalJointSeq n f (actualReferenceVecL2 f) A))=0)↔
      ∀ᵐ z:UnitTorus2 ∂volume,z∈actualMomentumBall δ→∀B:Finset Site,
        actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z B=0:=by
  constructor
  · intro h
    letI:Countable (JointDegreeRep n):=actualJointDegreeRepCountable n
    have hh:∀ᵐ z:UnitTorus2 ∂volume,∀A:JointDegreeRep n,z∈actualMomentumBall δ→
      jointMomentumSpectrum (physicalJointSeq n f (actualReferenceVecL2 f) A) z=0:=
      ae_all_iff.mpr (fun A=>(actualTorusBallSpectrumZeroIff δ _).mp (h A))
    filter_upwards [hh] with z hz hB B
    unfold actualReferenceFiberOfSpectrum actualCovariantFiber
    split_ifs with hc
    · dsimp only
      rw [hz _ hB,mul_zero]
    · rfl
  · intro h A
    apply (actualTorusBallSpectrumZeroIff δ _).mpr
    filter_upwards [h] with z hz hB
    have he:=hz hB A.val.val.val
    unfold actualReferenceFiberOfSpectrum at he
    rw [actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero])] at he
    exact he

theorem actualReferenceInverseFiberGap (n:ℕ) (hn:0<n) (δ lam t:ℝ) (hlam:0<lam) (ht:1≤t)
    (u:GlobalCloudL2)
    (hU:∀ᵐ z:UnitTorus2 ∂volume,z∈actualMomentumBall δ→∀B,
      actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z B=0):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    ∀ᵐ z:UnitTorus2 ∂volume,z∈actualMomentumBall δ→∀B,
      actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z B=0:=by
  intro inv
  let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
  let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
  filter_upwards [hU,actualReferenceSpectrum_finite n hn inv,actualReferencePhysicalDualEnergy n hn lam t hlam ht u] with z hu hg he hz B
  have hzero:actualReferenceFiberMassInner n (g z) (f z)=0:=by
    unfold actualReferenceFiberMassInner
    simp_rw [show ∀B,f z B=0 from hu hz,mul_zero,tsum_zero]
  change (actualReferenceFiberMassInner n (g z) (f z)).re=actualReferenceFiberAuxEnergy n lam t (g z) at he
  rw [hzero,Complex.zero_re] at he
  unfold actualReferenceFiberAuxEnergy at he
  have hm:0≤(actualFiberMass n (g z)).toReal:=ENNReal.toReal_nonneg
  have hE:0≤(actualFiberEnergy n (g z)).toReal:=ENNReal.toReal_nonneg
  have hzM:(actualFiberMass n (g z)).toReal=0:=by nlinarith [mul_nonneg (show 0≤t/4 by linarith) hE]
  have hM:actualFiberMass n (g z)=0:=by
    have h:=ENNReal.ofReal_toReal hg.1
    change ENNReal.ofReal (actualFiberMass n (g z)).toReal=actualFiberMass n (g z) at h
    rw [hzM,ENNReal.ofReal_zero] at h
    exact h.symm
  have hRep:∀A:JointDegreeRep n,g z A.val.val.val=0:=by
    intro A
    have h:ENNReal.ofReal (‖g z A.val.val.val‖^2)≤actualFiberMass n (g z):=ENNReal.le_tsum A
    rw [hM] at h
    have hh:ENNReal.ofReal (‖g z A.val.val.val‖^2)=0:=le_antisymm h (zero_le _)
    rw [ENNReal.ofReal_eq_zero] at hh
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (g z A.val.val.val)])
  change g z B=0
  unfold g actualReferenceFiberOfSpectrum actualCovariantFiber
  split_ifs with hc
  · have h:=hRep (actualJointOrbitEquiv n ⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩).1
    unfold g actualReferenceFiberOfSpectrum at h
    rw [actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero])] at h
    dsimp only
    rw [h,mul_zero]
  · rfl

theorem actualBallisticTestFiberGap (n:ℕ) (hn:0<n) (δ lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2)
    (hU:∀A:JointDegreeRep n,ballSpectrum δ (jointMomentumSpectrum (physicalJointSeq n u (actualReferenceVecL2 u) A))=0):
    let H:=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u
    ∀A:JointDegreeRep n,ballSpectrum δ (jointMomentumSpectrum (physicalJointSeq n H (actualReferenceVecL2 H) A))=0:=by
  intro H
  apply (actualReferenceFiberGapIff n hn δ H).mpr
  filter_upwards [actualReferenceInverseFiberGap n hn δ lam t hlam ht u ((actualReferenceFiberGapIff n hn δ u).mp hU),
    actualBallisticTestCloudFiber n hn lam t w α ρ hlam ht hα v u] with z hz h hzB B
  rw [h B,hz hzB B,mul_zero]

#print axioms actualTorusBallSpectrumZeroIff
#print axioms actualReferenceFiberGapIff
#print axioms actualReferenceInverseFiberGap
#print axioms actualBallisticTestFiberGap
end
end ASEPTwoPin
