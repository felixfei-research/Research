import ASEPFiniteRangeCovariancePositiveSpanning
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem asepFiniteRangeClosedGraphSecondUnique (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈asepFiniteRangeClosedGeneratorGraph ρ D p) (hb:b∈asepFiniteRangeClosedGeneratorGraph ρ D p) (he:a.1=b.1):a.2=b.2:=by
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
  rw [asepFiniteRangeClosedGraphActual ρ hρ hρ1 D hD p hp hpos] at ha hb
  have ha':= (actualPalmIntegralGeneratorGraphDerivative P hP hP0 hSem hCont a).mp ha
  have hb':= (actualPalmIntegralGeneratorGraphDerivative P hP hP0 hSem hCont b).mp hb
  rw [he] at ha'
  have h:UniqueDiffWithinAt ℝ (Ici (0:ℝ)) 0:=uniqueDiffOn_Ici _ _ (by simp)
  exact (ha'.derivWithin h).symm.trans (hb'.derivWithin h)

def asepFiniteRangeCommonCylinderCore:Submodule ℂ GlobalCloudL2 where
  carrier:={f|∃V:Finset Site,∀B,¬B⊆V→f B=0}
  zero_mem' :=⟨∅,by simp⟩
  add_mem' :=by
    rintro f g ⟨V,hV⟩ ⟨W,hW⟩
    refine ⟨V∪W,?_⟩
    intro B hB
    change f B+g B=0
    rw [hV B (fun h=>hB (h.trans Finset.subset_union_left)),hW B (fun h=>hB (h.trans Finset.subset_union_right)),zero_add]
  smul_mem' :=by
    rintro c f ⟨V,hV⟩
    refine ⟨V,?_⟩
    intro B hB
    change c*f B=0
    rw [hV B hB,mul_zero]

theorem asepFiniteRangeCommonCylinderGraphExists (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (f:asepFiniteRangeCommonCylinderCore):
    ∃a∈asepFiniteRangeCylinderGraph ρ D p,a.1=f.1:=by
  obtain ⟨V,hV⟩:=f.2
  let g:Finset Site→ℂ:=f.1
  refine ⟨(actualPalmCylinderLp V g hV,asepFiniteRangeCylinderGeneratorLp ρ D p V g hV),
    Submodule.subset_span ⟨V,g,hV,rfl⟩,?_⟩
  apply lp.ext
  rfl

def asepFiniteRangeCommonCylinderGraphLift (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    asepFiniteRangeCommonCylinderCore→ₗ[ℂ] (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure where
  toFun f:=⟨(asepFiniteRangeCommonCylinderGraphExists ρ D p f).choose,
    Submodule.le_topologicalClosure _ (asepFiniteRangeCommonCylinderGraphExists ρ D p f).choose_spec.1⟩
  map_add' f g:=by
    apply Subtype.ext
    have hf:=(asepFiniteRangeCommonCylinderGraphExists ρ D p f).choose_spec
    have hg:=(asepFiniteRangeCommonCylinderGraphExists ρ D p g).choose_spec
    have he:=(asepFiniteRangeCommonCylinderGraphExists ρ D p (f+g)).choose_spec
    let a:=(asepFiniteRangeCommonCylinderGraphExists ρ D p (f+g)).choose
    let b:=(asepFiniteRangeCommonCylinderGraphExists ρ D p f).choose+(asepFiniteRangeCommonCylinderGraphExists ρ D p g).choose
    change a=b
    have h:a.1=b.1:=by change _=_+_;rw [he.2,hf.2,hg.2];rfl
    exact Prod.ext h (asepFiniteRangeClosedGraphSecondUnique ρ hρ hρ1 D hD p hp hpos a b
      (Submodule.le_topologicalClosure _ he.1) (Submodule.le_topologicalClosure _ (Submodule.add_mem _ hf.1 hg.1)) h)
  map_smul' c f:=by
    apply Subtype.ext
    have hf:=(asepFiniteRangeCommonCylinderGraphExists ρ D p f).choose_spec
    have he:=(asepFiniteRangeCommonCylinderGraphExists ρ D p (c • f)).choose_spec
    let a:=(asepFiniteRangeCommonCylinderGraphExists ρ D p (c • f)).choose
    let b:=c • (asepFiniteRangeCommonCylinderGraphExists ρ D p f).choose
    change a=b
    have h:a.1=b.1:=by change _=c • _;rw [he.2,hf.2];rfl
    exact Prod.ext h (asepFiniteRangeClosedGraphSecondUnique ρ hρ hρ1 D hD p hp hpos a b
      (Submodule.le_topologicalClosure _ he.1) (Submodule.le_topologicalClosure _ (Submodule.smul_mem _ c hf.1)) h)

#print axioms asepFiniteRangeClosedGraphSecondUnique
#print axioms asepFiniteRangeCommonCylinderGraphExists
#print axioms asepFiniteRangeCommonCylinderGraphLift
end
end ASEPTwoPin
