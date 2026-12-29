import ASEPFiniteRangeActualPhysicalArrowEnergyExact
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeCylinderGraphFirstSupport (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈asepFiniteRangeCylinderGraph ρ D p):
    ∃V:Finset Site,∀B,¬B⊆V→a.1 B=0:=by
  unfold asepFiniteRangeCylinderGraph at ha
  induction ha using Submodule.span_induction with
  | mem a ha=>
    obtain ⟨V,g,hG,rfl⟩:=ha
    exact ⟨V,hG⟩
  | zero=>exact ⟨∅,by simp⟩
  | add a b ha hb iha ihb=>
    obtain ⟨V,hV⟩:=iha
    obtain ⟨W,hW⟩:=ihb
    refine ⟨V∪W,?_⟩
    intro B hB
    change a.1 B+b.1 B=0
    rw [hV B (fun h=>hB (h.trans Finset.subset_union_left)),hW B (fun h=>hB (h.trans Finset.subset_union_right)),zero_add]
  | smul c a ha ih=>
    obtain ⟨V,hV⟩:=ih
    refine ⟨V,?_⟩
    intro B hB
    change c*a.1 B=0
    rw [hV B hB,mul_zero]

theorem asepFiniteRangeCylinderGraphExactPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈asepFiniteRangeCylinderGraph ρ D p):
    ∃(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      a=(actualPalmCylinderLp V g hG,asepFiniteRangeCylinderGeneratorLp ρ D p V g hG):=by
  obtain ⟨V,hV⟩:=asepFiniteRangeCylinderGraphFirstSupport ρ D p a ha
  let g:Finset Site→ℂ:=a.1
  have h1:a.1=actualPalmCylinderLp V g hV:=by apply lp.ext;rfl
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
  have hc: a∈asepFiniteRangeClosedGeneratorGraph ρ D p:=(asepFiniteRangeCylinderGraph ρ D p).le_topologicalClosure ha
  rw [asepFiniteRangeClosedGraphActual ρ hρ hρ1 D hD p hp hpos] at hc
  have hd:HasDerivWithinAt (fun t=>P t a.1) a.2 (Ici 0) 0:=
    (actualPalmIntegralGeneratorGraphDerivative P hP hP0 hSem hCont a).mp hc
  rw [h1] at hd
  have hd2:=asepFiniteRangeHilbertCylinderDerivative ρ hρ hρ1 D hD p hp hpos V g hV
  have h2:a.2=asepFiniteRangeCylinderGeneratorLp ρ D p V g hV:=
    (hd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (hd2.derivWithin (uniqueDiffWithinAt_Ici 0))
  exact ⟨V,g,hV,Prod.ext h1 h2⟩
#print axioms asepFiniteRangeCylinderGraphFirstSupport
#print axioms asepFiniteRangeCylinderGraphExactPair
end
end ASEPTwoPin
