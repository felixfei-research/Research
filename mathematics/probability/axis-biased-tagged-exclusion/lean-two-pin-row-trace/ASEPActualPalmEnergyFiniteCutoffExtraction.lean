import ASEPActualPalmReferenceEnergyCompletion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1800000

theorem actualEnergyExtensionClosedProperty {M H E:Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G:M→ₗ[ℂ] H) (S:(LinearMap.range G).topologicalClosure→L[ℂ] E) (A:Set E) (hA:IsClosed A)
    (h:∀m,S ⟨G m,(LinearMap.range G).le_topologicalClosure ⟨m,rfl⟩⟩∈A):
    ∀u:(LinearMap.range G).topologicalClosure,S u∈A:=by
  let K:=LinearMap.range G
  let Q:=K.topologicalClosure
  let j:K→L[ℂ] Q:=(Submodule.inclusion K.le_topologicalClosure).mkContinuous 1 (fun x=>by simp)
  have hd:DenseRange j:=by
    intro x
    apply closure_subtype.mpr
    have hset:Subtype.val '' Set.range j=(K:Set H):=by
      ext y
      constructor
      · rintro ⟨z,⟨b,rfl⟩,rfl⟩;exact b.2
      · intro hy;exact ⟨j ⟨y,hy⟩,⟨_,rfl⟩,rfl⟩
    rw [hset,←Submodule.topologicalClosure_coe]
    exact x.2
  intro u
  apply closure_minimal _ (hA.preimage S.continuous) (hd u)
  rintro z ⟨x,rfl⟩
  obtain ⟨m,hm⟩:=x.2
  have he:j x=⟨G m,K.le_topologicalClosure ⟨m,rfl⟩⟩:=Subtype.ext hm.symm
  rw [he]
  exact h m

theorem actualPalmEnergyFiniteGappedCutoff (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (N:ℕ) (q:ℕ→UnitTorus2→ℝ) (hq:∀n,Measurable (q n)) (hb:∀n z,0≤q n z∧q n z≤1)
    (δ:ℝ) (hδ:0<δ) (hgap:∀n z,0<n→physicalMomentumRadius z<δ→q n z=0):
    ∃S:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] GlobalCloudL2,
      (∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,
        S ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩=
        actualFiniteHomogeneousTestSum (Finset.range N) (fun k=>actualFixedCutoffLp (k+1) (by omega) (q (k+1)) (hq _) (hb _) a.1))∧
      (∀u,actualDegreeAtMost N (S u))∧(∀u,S u ∅=0):=by
  let K:=actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos
  choose T hT using fun k:ℕ=>actualPalmEnergyGappedExtractionExtension ρ hρ hρ1 p hp hpos hx hy (k+1) (by omega)
    (q (k+1)) (hq _) (hb _) δ hδ (fun z hz=>hgap _ z (by omega) hz)
  let S:K→L[ℂ] GlobalCloudL2:=∑k∈Finset.range N,T k
  have he (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
      S ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩=
        actualFiniteHomogeneousTestSum (Finset.range N) (fun k=>actualFixedCutoffLp (k+1) (by omega) (q (k+1)) (hq _) (hb _) a.1):=by
    unfold S actualFiniteHomogeneousTestSum
    rw [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k hk
    exact hT k a ha
  refine ⟨S,he,?_ ,?_⟩
  · let A:Set GlobalCloudL2:=actualPalmDegreeAtMostSubmodule N
    have hA:IsClosed A:=actualPalmDegreeAtMostSubmoduleClosed N
    suffices H:∀u:K,S u∈A from fun u=>(actualPalmDegreeAtMostSubmoduleMem _ _).mp (H u)
    apply actualEnergyExtensionClosedProperty (actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos) S A hA
    intro a
    change S ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a.1 a.2,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a.1 a.2⟩∈A
    rw [he,show A=(actualPalmDegreeAtMostSubmodule N:Set GlobalCloudL2) from rfl]
    apply (actualPalmDegreeAtMostSubmoduleMem _ _).mpr
    apply actualFiniteHomogeneousTestSumDegreeAtMost _ _ (fun k=>actualFixedCutoffLpHomogeneous _ _ _ _ _ _) N
    intro k hk;have:=Finset.mem_range.mp hk;omega
  · let A:Set GlobalCloudL2:={f|f ∅=0}
    have hA:IsClosed A:=isClosed_eq (actualPalmL2CoeffEval ∅).continuous continuous_const
    apply actualEnergyExtensionClosedProperty (actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos) S A hA
    intro a
    change S ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a.1 a.2,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a.1 a.2⟩ ∅=0
    rw [he]
    change actualPalmL2CoeffEval ∅ (∑k∈Finset.range N,actualFixedCutoffLp (k+1) (by omega) (q (k+1)) (hq _) (hb _) a.1.1)=0
    rw [map_sum]
    apply Finset.sum_eq_zero;intro k hk
    change actualFixedCutoffLp (k+1) (by omega) (q (k+1)) (hq _) (hb _) a.1.1 ∅=0
    exact actualFixedCutoffLpHomogeneous _ _ _ _ _ _ ∅ (by simp)

#print axioms actualEnergyExtensionClosedProperty
#print axioms actualPalmEnergyFiniteGappedCutoff
end
end ASEPTwoPin
