import ASEPFiniteRangeCylinderResolventDense
import ASEPActualPalmSemigroupCylinderCore
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeCylinderGraph (ρ:ℝ) (D:Finset Site) (p:Site→ℝ):Submodule ℂ (GlobalCloudL2×GlobalCloudL2):=
  Submodule.span ℂ {z|∃(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
    z=(actualPalmCylinderLp V g hG,asepFiniteRangeCylinderGeneratorLp ρ D p V g hG)}

theorem asepFiniteRangeCylinderGraphResolventImage (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (lam:ℝ):
    Submodule.map (actualPalmGraphResolventMap lam).toLinearMap (asepFiniteRangeCylinderGraph ρ D p)=
      asepFiniteRangeCylinderResolventRange ρ D p lam:=by
  unfold asepFiniteRangeCylinderGraph asepFiniteRangeCylinderResolventRange
  rw [Submodule.map_span]
  congr 1
  ext u
  constructor
  · rintro ⟨z,⟨V,g,hG,rfl⟩,rfl⟩
    exact ⟨V,g,hG,rfl⟩
  · rintro ⟨V,g,hG,rfl⟩
    exact ⟨_,⟨V,g,hG,rfl⟩,rfl⟩

theorem asepFiniteRangeGraphCoreFromDenseResolvent (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (lam:ℝ) (hlam:0<lam)
    (G:Submodule ℂ (GlobalCloudL2×GlobalCloudL2)) (hG:IsClosed (G:Set (GlobalCloudL2×GlobalCloudL2)))
    (hsub:asepFiniteRangeCylinderGraph ρ D p≤G) (hd:∀z∈G,(inner ℂ z.1 z.2).re≤0)
    (hrange:(asepFiniteRangeCylinderResolventRange ρ D p lam).topologicalClosure=⊤):
    (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure=G:=by
  let H:=(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure
  have hHG:H≤G:=Submodule.topologicalClosure_minimal _ hsub hG
  have hH:∀z∈H,(inner ℂ z.1 z.2).re≤0:=fun z hz=>hd z (hHG hz)
  haveI:IsClosed (H:Set (GlobalCloudL2×GlobalCloudL2)):=Submodule.isClosed_topologicalClosure _
  haveI:CompleteSpace H:=IsClosed.completeSpace_coe
  let T:=fun z:H=>actualPalmGraphResolventMap lam z.1
  have hT:AntilipschitzWith (⟨max (1/lam) 2,le_trans (by norm_num:0≤(2:ℝ)) (le_max_right _ _)⟩:NNReal) T:=
    actualPalmClosedDissipativeGraphResolventAntilipschitz lam hlam H hH
  have htcont:UniformContinuous T:=(actualPalmGraphResolventMap lam).uniformContinuous.comp uniformContinuous_subtype_val
  have hclosed:IsClosed (Set.range T):=hT.isClosed_range htcont
  have hcontain:(asepFiniteRangeCylinderResolventRange ρ D p lam:Set GlobalCloudL2)⊆Set.range T:=by
    intro z hz
    rw [←asepFiniteRangeCylinderGraphResolventImage] at hz
    obtain ⟨a,ha,he⟩:=Submodule.mem_map.mp hz
    exact ⟨⟨a,Submodule.le_topologicalClosure _ ha⟩,he⟩
  have hon:∀z:GlobalCloudL2,z∈Set.range T:=by
    intro z
    apply closure_minimal hcontain hclosed
    change z∈((asepFiniteRangeCylinderResolventRange ρ D p lam).topologicalClosure:Set GlobalCloudL2)
    rw [hrange]
    simp
  apply le_antisymm hHG
  intro z hz
  obtain ⟨w,hw⟩:=hon (actualPalmGraphResolventMap lam z)
  have hi:=actualPalmClosedDissipativeGraphResolventAntilipschitz lam hlam G hd |>.injective
  have hEq:(⟨w.1,hHG w.2⟩:G)=⟨z,hz⟩:=hi hw
  have he:w.1=z:=congrArg Subtype.val hEq
  rw [←he]
  exact w.2

def asepFiniteRangeClosedGeneratorGraph (ρ:ℝ) (D:Finset Site) (p:Site→ℝ):Submodule ℂ (GlobalCloudL2×GlobalCloudL2):=
  (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure

theorem asepFiniteRangeClosedGraphActual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    asepFiniteRangeClosedGeneratorGraph ρ D p=actualPalmIntegralGeneratorGraph
       (asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp)
       (asepFiniteRangeHilbertSemigroupRealStrongContinuous ρ hρ hρ1 D hD p hp hpos):=by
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
  unfold asepFiniteRangeClosedGeneratorGraph
  apply asepFiniteRangeGraphCoreFromDenseResolvent ρ D p 1 (by norm_num) _
    (actualPalmIntegralGeneratorGraphClosed P hP hCont)
  · rw [asepFiniteRangeCylinderGraph,Submodule.span_le]
    rintro z ⟨V,g,hG,rfl⟩
    exact (actualPalmIntegralGeneratorGraphDerivative P hP hP0 hSem hCont _).mpr
      (asepFiniteRangeHilbertCylinderDerivative ρ hρ hρ1 D hD p hp hpos V g hG)
  · intro z hz
    exact actualPalmContractionGeneratorDissipative (fun t=>(P t).restrictScalars ℝ) hP hP0 z.1 z.2
      ((actualPalmIntegralGeneratorGraphDerivative P hP hP0 hSem hCont z).mp hz)
  · exact asepFiniteRangeCylinderResolventDense ρ hρ hρ1 D hD p hp 1 (by norm_num)

#print axioms asepFiniteRangeClosedGraphActual
#print axioms asepFiniteRangeCylinderGraphResolventImage
#print axioms asepFiniteRangeGraphCoreFromDenseResolvent
end
end ASEPTwoPin
