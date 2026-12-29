import ASEPFiniteRangeSemigroupAdjointGlobal
import ASEPActualPalmReflectedPairIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeKernelRealPairInner (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F G:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0):
    (∫z:ActualPalmConfig×ActualPalmConfig,(F.1 z.1).re*(G.1 z.2).re ∂
      (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (asepFiniteRangeEnvironmentKernel D p hp t ht))=
    (inner ℂ (actualPalmSupClosureL2Map ρ hρ hρ1 F)
      (asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp t (actualPalmSupClosureL2Map ρ hρ hρ1 G))).re:=by
  rw [asepFiniteRangeKernelRealPairIntegral ρ hρ hρ1 D]
  let P:=asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht
  have he:∀η,(F.1 η).re*((P G).1 η).re=(star (F.1 η)*(P G).1 η).re:=by
    intro η
    rw [Complex.mul_re]
    change _=((starRingEnd ℂ) (F.1 η)).re*_ - ((starRingEnd ℂ) (F.1 η)).im*_
    rw [Complex.conj_re,Complex.conj_im,hF]
    ring
  change (∫η,(F.1 η).re*((P G).1 η).re ∂actualPalmBernoulliMeasure ρ hρ hρ1)=_
  simp_rw [he]
  rw [actualPalmSupBernoulliRealInner,asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp _ ht,asepFiniteRangeHilbertSemigroupIntertwine]

theorem asepFiniteRangeKernelReflectedRealPairIntegral (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (t:ℝ) (ht:0≤t) (F G:actualPalmCylinderSupClosure)
    (hF:∀η,(F.1 η).im=0) (hG:∀η,(G.1 η).im=0):
    (∫z:ActualPalmConfig×ActualPalmConfig,(F.1 z.1).re*(G.1 z.2).re ∂
      (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (asepFiniteRangeEnvironmentKernel D p hp t ht))=
    (∫z:ActualPalmConfig×ActualPalmConfig,(G.1 z.1).re*(F.1 z.2).re ∂
      (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (asepFiniteRangeEnvironmentKernel D (fun z=>p (-z)) (fun z=>hp _) t ht)):=by
  rw [asepFiniteRangeKernelRealPairInner D hD _ _ _ _ _ _ _ _ _ hF,
    asepFiniteRangeKernelRealPairInner D hD _ _ _ _ _ _ _ _ _ hG]
  have h:=asepFiniteRangeHilbertSemigroupAdjoint ρ hρ hρ1 D hD p hp hpos
    (actualPalmSupClosureL2Map ρ hρ hρ1 F) (actualPalmSupClosureL2Map ρ hρ hρ1 G) t ht
  have hE:D.image (fun z=>-z)=D:=by
    ext z;constructor
    · intro hz;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz;exact (hSym w).mpr hw
    · intro hz;exact Finset.mem_image.mpr ⟨-z,(hSym z).mpr hz,neg_neg _⟩
  dsimp only at h
  -- Proof arguments are irrelevant once the reflected support is identified.
  simp only [hE] at h
  rw [h,←inner_conj_symm,Complex.conj_re]

#print axioms asepFiniteRangeKernelRealPairInner
#print axioms asepFiniteRangeKernelReflectedRealPairIntegral
end
end ASEPTwoPin
