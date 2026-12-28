import ASEPActualCutoffFiniteGapSupport
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPhysicalBoundedSpectrum_ae (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:JointDegreeRep n):
    ∀ᵐ z:UnitTorus2 ∂volume,jointMomentumSpectrum
      (physicalJointSeq n (actualPhysicalBoundedMultiplier n hn p hp hb g hg) (actualPhysicalBoundedMultiplierL2 n hn p hp hb g hg) A) z=
      (p z:ℂ)*jointMomentumSpectrum (physicalJointSeq n g hg A) z:=by
  rw [actualPhysicalBoundedMultiplierJointSeq]
  unfold actualBoundedJointMultiplier
  rw [jointMomentumSpectrum_inverse]
  exact actualBoundedTorusMultiplier_ae p hp hb (jointMomentumSpectrum (physicalJointSeq n g hg A))

theorem actualPhysicalBoundedMultiplierZero (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (h0:∀z,p z=0) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualPhysicalBoundedMultiplier n hn p hp hb g hg=0:=by
  funext B
  by_cases hc:B.card=n
  · let A0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [hc])⟩,hc⟩
    let q:=actualJointOrbitEquiv n A0
    have he:jointPhysicalShift q.1 (jointIndexEquiv.symm (q.2))=B:=by
      change ((actualJointOrbitEquiv n).symm (q.1,q.2)).val.val=B
      change ((actualJointOrbitEquiv n).symm q).val.val=B
      rw [Equiv.symm_apply_apply]
    rw [←he,actualPhysicalBoundedMultiplier_orbit]
    have hzero:actualBoundedTorusMultiplier p hp hb (jointMomentumSpectrum (physicalJointSeq n g hg q.1))=0:=by
      apply Lp.ext
      filter_upwards [actualBoundedTorusMultiplier_ae p hp hb (jointMomentumSpectrum (physicalJointSeq n g hg q.1)),Lp.coeFn_zero (α:=UnitTorus2) (E:=ℂ) (p:=2) (μ:=volume)] with z hz hzero
      rw [hz,h0,Complex.ofReal_zero,zero_mul]
      exact hzero.symm
    unfold actualBoundedJointMultiplier jointSpectrumToOrbit
    rw [hzero,map_zero]
    simp
  · rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ _ hc]
    rfl

theorem actualCutoffFiniteGapPhysical (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1) (A:ℝ) (hA:0<A)
    (hstop:∀t≥A,χ2 t=0) (γ c C R:ℝ) (hγ:0<γ) (hc:0<c) (hC:0<C) (hR:0<R):
    ∃N:ℕ,∃δ:ℝ,0<δ∧∀ (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2),
      let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
      let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
      let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
      let F:=actualPhysicalBoundedMultiplier n hn p hp hb g hg
      let hF:=actualPhysicalBoundedMultiplierL2 n hn p hp hb g hg
      (N≤n→F=0)∧∀ A:JointDegreeRep n,∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z≤δ→
        jointMomentumSpectrum (physicalJointSeq n F hF A) z=0:=by
  obtain ⟨N,δ,hδ,h⟩:=actualCutoffFiniteGapSupport χ1 χ2 A hA hstop γ c C R hγ hc hC hR
  refine ⟨N,δ,hδ,?_⟩
  intro n hn g hg p hp hb F hF
  constructor
  · intro hN
    apply actualPhysicalBoundedMultiplierZero n hn p hp hb _ g hg
    intro z
    by_contra hne
    exact (not_lt_of_ge hN) (h n z hn hne).1
  · intro B
    filter_upwards [actualPhysicalBoundedSpectrum_ae n hn p hp hb g hg B] with z hz hrad
    rw [hz]
    have hzero:p z=0:=by
      by_contra hne
      exact (not_lt_of_ge hrad) (h n z hn hne).2
    simp [hzero]

#print axioms actualCutoffFiniteGapPhysical
end
end ASEPTwoPin
