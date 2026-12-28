import ASEPActualPalmInfiniteSupStrongContinuity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCylinderCoeffUnique (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (he:actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h):
    g=h:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  apply actualCylinderEvalInjective ρ s hs hχ (V∪W) g h
  · intro B hB
    exact hg B (fun h=>hB (h.trans Finset.subset_union_left))
  · intro B hB
    exact hh B (fun h=>hB (h.trans Finset.subset_union_right))
  · intro η
    rw [←actualCylinderEvalEnlarge ρ s V _ Finset.subset_union_left g hg,
      ←actualCylinderEvalEnlarge ρ s W _ Finset.subset_union_right h hh]
    exact congrFun he η

theorem actualPalmCylinderFiniteRepresentation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSubmodule):
    ∃V:Finset Site,∃g:Finset Site→ℂ,(∀B,¬B⊆V→g B=0)∧
      ((F:ActualPalmBoundedObservable):ActualPalmObservable)=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g:=by
  obtain ⟨V,hV⟩:=F.property
  obtain ⟨g,hg,_,he⟩:=actualPalmBoundedCylinderRepresentation ρ hρ hρ1 F V hV
  exact ⟨V,g,hg,he⟩

def actualPalmSupCylinderCoeffLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSubmodule):GlobalCloudL2:=
  let e:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 F
  actualPalmCylinderLp e.choose e.choose_spec.choose e.choose_spec.choose_spec.1

theorem actualPalmSupCylinderCoeffLpExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSubmodule)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (he:((F:ActualPalmBoundedObservable):ActualPalmObservable)=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g):
    actualPalmSupCylinderCoeffLp ρ hρ hρ1 F=actualPalmCylinderLp V g hg:=by
  let e:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 F
  apply lp.ext
  change e.choose_spec.choose=g
  exact actualPalmCylinderCoeffUnique ρ hρ hρ1 _ V _ g e.choose_spec.choose_spec.1 hg
    (e.choose_spec.choose_spec.2.symm.trans he)

#print axioms actualPalmCylinderCoeffUnique
#print axioms actualPalmSupCylinderCoeffLpExact
end
end ASEPTwoPin
