import ASEPFiniteRangeGraphCoreClosure
import ASEPActualPalmGraphAdjointEquality
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
theorem asepFiniteRangeClosedGraphDenseResolventOnto (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (lam:ℝ) (hlam:0<lam)
    (G:Submodule ℂ (GlobalCloudL2×GlobalCloudL2)) (hG:IsClosed (G:Set (GlobalCloudL2×GlobalCloudL2)))
    (hsub:asepFiniteRangeCylinderGraph ρ D p≤G) (hd:∀z∈G,(inner ℂ z.1 z.2).re≤0)
    (hrange:(asepFiniteRangeCylinderResolventRange ρ D p lam).topologicalClosure=⊤):
    ∀f:GlobalCloudL2,∃z∈G,actualPalmGraphResolventMap lam z=f:=by
  haveI:IsClosed (G:Set (GlobalCloudL2×GlobalCloudL2)):=hG
  haveI:CompleteSpace G:=IsClosed.completeSpace_coe
  let T:=fun z:G=>actualPalmGraphResolventMap lam z.1
  have hT:=actualPalmClosedDissipativeGraphResolventAntilipschitz lam hlam G hd
  have hclosed:IsClosed (Set.range T):=hT.isClosed_range ((actualPalmGraphResolventMap lam).uniformContinuous.comp uniformContinuous_subtype_val)
  have hcontain:(asepFiniteRangeCylinderResolventRange ρ D p lam:Set GlobalCloudL2)⊆Set.range T:=by
    intro z hz
    rw [←asepFiniteRangeCylinderGraphResolventImage] at hz
    obtain ⟨a,ha,he⟩:=Submodule.mem_map.mp hz
    exact ⟨⟨a,hsub ha⟩,he⟩
  intro f
  have hf:f∈Set.range T:=by
    apply closure_minimal hcontain hclosed
    change f∈((asepFiniteRangeCylinderResolventRange ρ D p lam).topologicalClosure:Set GlobalCloudL2)
    rw [hrange]
    simp
  obtain ⟨z,hz⟩:=hf
  exact ⟨z.1,z.2,hz⟩

theorem asepFiniteRangeClosedGraphDissipative (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    ∀z∈asepFiniteRangeClosedGeneratorGraph ρ D p,(inner ℂ z.1 z.2).re≤0:=by
  let P:=asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp
  have hP:∀t≥0,∀u,‖P t u‖≤‖u‖:=asepFiniteRangeHilbertSemigroupRealContract ρ hρ hρ1 D hD p hp
  have hP0:∀u,P 0 u=u:=by
    intro u;unfold P;rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp 0 le_rfl,
      asepFiniteRangeHilbertSemigroupZero,ContinuousLinearMap.one_apply]
  have hSem:∀a b:ℝ,0≤a→0≤b→∀u,P (a+b) u=P a (P b u):=by
    intro a b ha hb u
    unfold P
    rw [asepFiniteRangeHilbertSemigroupRealAdd ρ hρ hρ1 D hD p hp a b ha hb,ContinuousLinearMap.mul_apply]
  let hCont:=asepFiniteRangeHilbertSemigroupRealStrongContinuous ρ hρ hρ1 D hD p hp hpos
  intro z hz
  rw [asepFiniteRangeClosedGraphActual ρ hρ hρ1 D hD p hp hpos] at hz
  exact actualPalmContractionGeneratorDissipative (fun t=>(P t).restrictScalars ℝ) hP hP0 z.1 z.2
    ((actualPalmIntegralGeneratorGraphDerivative P hP hP0 hSem hCont z).mp hz)

theorem asepFiniteRangeActualResolventOnto (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam):
    ∀f:GlobalCloudL2,∃z∈asepFiniteRangeClosedGeneratorGraph ρ D p,actualPalmGraphResolventMap lam z=f:=
  asepFiniteRangeClosedGraphDenseResolventOnto ρ D p lam hlam _ (Submodule.isClosed_topologicalClosure _)
    (Submodule.le_topologicalClosure _) (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos)
    (asepFiniteRangeCylinderResolventDense ρ hρ hρ1 D hD p hp lam hlam)

theorem asepFiniteRangeActualResolventUnique (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam):
    ∀f:GlobalCloudL2,∃!z:{z // z∈asepFiniteRangeClosedGeneratorGraph ρ D p},actualPalmGraphResolventMap lam z.1=f:=by
  intro f
  obtain ⟨z,hz,he⟩:=asepFiniteRangeActualResolventOnto ρ hρ hρ1 D hD p hp hpos lam hlam f
  refine ⟨⟨z,hz⟩,he,?_⟩
  intro w hw
  exact (actualPalmClosedDissipativeGraphResolventAntilipschitz lam hlam _
      (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos)).injective (hw.trans he.symm)

#print axioms asepFiniteRangeClosedGraphDenseResolventOnto
#print axioms asepFiniteRangeClosedGraphDissipative
#print axioms asepFiniteRangeActualResolventOnto
#print axioms asepFiniteRangeActualResolventUnique
end
end ASEPTwoPin
