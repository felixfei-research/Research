import ASEPActualPalmSemigroupAdjointGlobal
import ASEPActualPalmMarkedStationaryCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmKernelRealPairInner (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F G:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0):
    (∫z:ActualPalmConfig×ActualPalmConfig,(F.1 z.1).re*(G.1 z.2).re ∂
      (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (actualPalmMarkovKernel ρ hρ hρ1 p hp t ht))=
    (inner ℂ (actualPalmSupClosureL2Map ρ hρ hρ1 F)
      (actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp t (actualPalmSupClosureL2Map ρ hρ hρ1 G))).re:=by
  rw [actualPalmKernelRealPairIntegral]
  let P:=actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht
  have he:∀η,(F.1 η).re*((P G).1 η).re=(star (F.1 η)*(P G).1 η).re:=by
    intro η
    rw [Complex.mul_re]
    change _=((starRingEnd ℂ) (F.1 η)).re*_ - ((starRingEnd ℂ) (F.1 η)).im*_
    rw [Complex.conj_re,Complex.conj_im,hF]
    ring
  change (∫η,(F.1 η).re*((P G).1 η).re ∂actualPalmBernoulliMeasure ρ hρ hρ1)=_
  simp_rw [he]
  rw [actualPalmSupBernoulliRealInner,actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp _ ht,actualPalmHilbertSemigroupIntertwine]

theorem actualPalmKernelReflectedRealPairIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (t:ℝ) (ht:0≤t) (F G:actualPalmCylinderSupClosure)
    (hF:∀η,(F.1 η).im=0) (hG:∀η,(G.1 η).im=0):
    (∫z:ActualPalmConfig×ActualPalmConfig,(F.1 z.1).re*(G.1 z.2).re ∂
      (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (actualPalmMarkovKernel ρ hρ hρ1 p hp t ht))=
    (∫z:ActualPalmConfig×ActualPalmConfig,(G.1 z.1).re*(F.1 z.2).re ∂
      (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (actualPalmMarkovKernel ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp) t ht)):=by
  rw [actualPalmKernelRealPairInner _ _ _ _ _ _ _ _ _ hF,
    actualPalmKernelRealPairInner _ _ _ _ _ _ _ _ _ hG, actualPalmConstructedSemigroupAdjointGlobal ρ hρ hρ1 p hp hpos _ _ _ ht]
  rw [←inner_conj_symm,Complex.conj_re]

#print axioms actualPalmKernelRealPairInner
#print axioms actualPalmKernelReflectedRealPairIntegral
end
end ASEPTwoPin
