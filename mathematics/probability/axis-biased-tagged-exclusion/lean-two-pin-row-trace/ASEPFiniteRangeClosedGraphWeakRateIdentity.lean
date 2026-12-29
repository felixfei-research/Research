import ASEPFiniteRangeDriftPhysicalExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem asepFiniteRangeCylinderRateSmul (ρ:ℝ) (S:Finset Site) (p:Site→ℝ) (c:ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    asepFiniteRangeCylinderGenerator ρ S (fun z=>c*p z) V g=
      (c:ℂ) • asepFiniteRangeCylinderGenerator ρ S p V g:=by
  funext B
  unfold asepFiniteRangeCylinderGenerator
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]

theorem asepFiniteRangeCylinderLpRateAdd (ρ:ℝ) (S:Finset Site) (p q:Site→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    asepFiniteRangeCylinderGeneratorLp ρ S (p+q) V g hG=
      asepFiniteRangeCylinderGeneratorLp ρ S p V g hG+asepFiniteRangeCylinderGeneratorLp ρ S q V g hG:=by
  apply lp.ext
  funext B
  exact congrFun (asepFiniteRangeCylinderRateAdd ρ S p q V g) B

theorem asepFiniteRangeCylinderLpRateSmul (ρ:ℝ) (S:Finset Site) (p:Site→ℝ) (c:ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    asepFiniteRangeCylinderGeneratorLp ρ S (fun z=>c*p z) V g hG=
      (c:ℂ) • asepFiniteRangeCylinderGeneratorLp ρ S p V g hG:=by
  apply lp.ext
  funext B
  exact congrFun (asepFiniteRangeCylinderRateSmul ρ S p c V g) B

theorem asepFiniteRangeClosedGraphTestAdjoint (ρ:ℝ) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈asepFiniteRangeClosedGeneratorGraph ρ S p)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    inner ℂ (actualPalmCylinderLp V g hG) a.2=
      inner ℂ (asepFiniteRangeCylinderGeneratorLp ρ (S.image (fun z=>-z)) (fun z=>p (-z)) V g hG) a.1:=by
  let b:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hG,asepFiniteRangeCylinderGeneratorLp ρ (S.image (fun z=>-z)) (fun z=>p (-z)) V g hG)
  have hb:b∈asepFiniteRangeClosedGeneratorGraph ρ (S.image (fun z=>-z)) (fun z=>p (-z)):=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨V,g,hG,rfl⟩)
  exact asepFiniteRangeClosedCylinderGraphAdjointPair ρ S hS p b a hb ha

theorem asepFiniteRangeClosedGraphWeakRateIdentity (ρ:ℝ) (S:Finset Site) (hS:∀z∈S,z≠0)
    (p q:Site→ℝ) (δ:ℝ)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈asepFiniteRangeClosedGeneratorGraph ρ S (fun z=>p z+δ*q z))
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    inner ℂ (actualPalmCylinderLp V g hG) a.2=
      inner ℂ (asepFiniteRangeCylinderGeneratorLp ρ (S.image (fun z=>-z)) (fun z=>p (-z)) V g hG) a.1+
      (δ:ℂ)*inner ℂ (asepFiniteRangeCylinderGeneratorLp ρ (S.image (fun z=>-z)) (fun z=>q (-z)) V g hG) a.1:=by
  rw [asepFiniteRangeClosedGraphTestAdjoint ρ S hS _ a ha V g hG]
  have he:(fun z:Site=>p (-z)+δ*q (-z))=(fun z:Site=>p (-z))+(fun z:Site=>δ*q (-z)):=rfl
  rw [he,asepFiniteRangeCylinderLpRateAdd,asepFiniteRangeCylinderLpRateSmul,inner_add_left,inner_smul_left]
  simp

#print axioms asepFiniteRangeCylinderRateSmul
#print axioms asepFiniteRangeCylinderLpRateAdd
#print axioms asepFiniteRangeCylinderLpRateSmul
#print axioms asepFiniteRangeClosedGraphTestAdjoint
#print axioms asepFiniteRangeClosedGraphWeakRateIdentity
end
end ASEPTwoPin
