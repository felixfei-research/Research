import ASEPActualPalmHilbertInvariantConstants
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmHilbertUnitInvariant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):
    actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp t (actualPalmCylinderLp ∅ actualPalmUnitCoeff actualPalmUnitCoeffSupport)=
      actualPalmCylinderLp ∅ actualPalmUnitCoeff actualPalmUnitCoeffSupport:=by
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) ∅ actualPalmUnitCoeff
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  have hF:J F=actualPalmCylinderLp ∅ actualPalmUnitCoeff actualPalmUnitCoeffSupport:=
    actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 ∅ actualPalmUnitCoeff actualPalmUnitCoeffSupport
  rw [actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp t ht,←hF,actualPalmHilbertSemigroupIntertwine]
  have hstep:actualPalmInfiniteSupStep ρ hρ hρ1 p hp t ht F=F:=by
    apply Subtype.ext
    have h:=actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht F
    have he:∀n:ℕ,actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F=(F:ActualPalmBoundedObservable):=by
      intro n
      apply lp.ext
      funext η
      rw [actualPalmBoundedFiniteSemigroupApply]
      have hF1:((F:ActualPalmBoundedObservable):ActualPalmObservable)=fun _=>1:=funext (actualPalmUnitCoeffEval ρ _)
      rw [hF1,actualPalmFiniteArrowPoissonConstant]
    simp only [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  change J (actualPalmInfiniteSupStep ρ hρ hρ1 p hp t ht F)=J F
  rw [hstep]

theorem actualPalmHilbertFixedSpace (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2):
    (∀t:ℝ,0≤t→actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp t f=f)↔
      f=(f ∅) • actualPalmCylinderLp ∅ actualPalmUnitCoeff actualPalmUnitCoeffSupport:=by
  constructor
  · intro hf
    apply lp.ext
    funext B
    change f B=f ∅*actualPalmUnitCoeff B
    by_cases h:B=∅
    · subst B;simp [actualPalmUnitCoeff]
    · rw [actualPalmHilbertInvariantConstants ρ hρ hρ1 p hp hpos f hf B (Finset.nonempty_iff_ne_empty.mpr h)]
      simp [actualPalmUnitCoeff,h]
  · intro hf t ht
    conv_lhs=>rw [hf]
    rw [map_smul,actualPalmHilbertUnitInvariant ρ hρ hρ1 p hp t ht]
    exact hf.symm

#print axioms actualPalmHilbertUnitInvariant
#print axioms actualPalmHilbertFixedSpace
end
end ASEPTwoPin
