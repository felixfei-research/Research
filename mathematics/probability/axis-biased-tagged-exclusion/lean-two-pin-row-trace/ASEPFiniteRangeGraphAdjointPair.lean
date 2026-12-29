import ASEPFiniteRangeActualResolvent
import ASEPActualPalmGraphAdjointPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
theorem asepFiniteRangeReflectedGeneratorExact (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    asepFiniteRangeCylinderGenerator ρ (D.image (fun z=>-z)) (fun z=>p (-z)) V g=
      asepFiniteRangeCylinderReflectedGenerator ρ D p V g:=by
  funext B
  unfold asepFiniteRangeCylinderGenerator asepFiniteRangeCylinderReflectedGenerator
  rw [Finset.sum_image (fun a _ b _ he=>neg_injective he)]
  simp

theorem asepFiniteRangeCylinderLpAdjoint (ρ:ℝ) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    inner ℂ (actualPalmCylinderLp V u hU) (asepFiniteRangeCylinderGeneratorLp ρ D p W v hV)=
      inner ℂ (asepFiniteRangeCylinderGeneratorLp ρ (D.image (fun z=>-z)) (fun z=>p (-z)) V u hU) (actualPalmCylinderLp W v hV):=by
  unfold asepFiniteRangeCylinderGeneratorLp
  rw [actualPalmCylinderLpInner,actualPalmCylinderLpInner,asepFiniteRangeReflectedGeneratorExact]
  exact asepFiniteRangeCylinderGeneratorAdjoint ρ D hD p V W u v hU hV

theorem asepFiniteRangeCylinderGraphAdjointPair (ρ:ℝ) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈asepFiniteRangeCylinderGraph ρ (D.image (fun z=>-z)) (fun z=>p (-z)))
    (hb:b∈asepFiniteRangeCylinderGraph ρ D p):
    inner ℂ a.1 b.2=inner ℂ a.2 b.1:=by
  unfold asepFiniteRangeCylinderGraph at ha hb
  induction ha using Submodule.span_induction with
  | mem a ha=>
    obtain ⟨V,u,hU,rfl⟩:=ha
    induction hb using Submodule.span_induction with
    | mem b hb=>
      obtain ⟨W,v,hV,rfl⟩:=hb
      exact asepFiniteRangeCylinderLpAdjoint ρ D hD p V W u v hU hV
    | zero=>simp
    | add x y hx hy ihx ihy=>simp [inner_add_right,ihx,ihy]
    | smul c x hx ih=>simp [inner_smul_right,ih]
  | zero=>simp
  | add x y hx hy ihx ihy=>simp [inner_add_left,ihx,ihy]
  | smul c x hx ih=>simp [inner_smul_left,ih]

theorem asepFiniteRangeClosedCylinderGraphAdjointPair (ρ:ℝ) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeCylinderGraph ρ (D.image (fun z=>-z)) (fun z=>p (-z))).topologicalClosure)
    (hb:b∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    inner ℂ a.1 b.2=inner ℂ a.2 b.1:=by
  have h1:∀x∈asepFiniteRangeCylinderGraph ρ (D.image (fun z=>-z)) (fun z=>p (-z)),inner ℂ x.1 b.2=inner ℂ x.2 b.1:=by
    intro x hx
    have hs:IsClosed {y:GlobalCloudL2×GlobalCloudL2|inner ℂ x.1 y.2=inner ℂ x.2 y.1}:=
      isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)
    apply closure_minimal _ hs hb
    intro y hy
    exact asepFiniteRangeCylinderGraphAdjointPair ρ D hD p x y hx hy
  have hs:IsClosed {x:GlobalCloudL2×GlobalCloudL2|inner ℂ x.1 b.2=inner ℂ x.2 b.1}:=
    isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
  exact closure_minimal h1 hs ha

#print axioms asepFiniteRangeCylinderLpAdjoint
#print axioms asepFiniteRangeCylinderGraphAdjointPair
#print axioms asepFiniteRangeClosedCylinderGraphAdjointPair
end
end ASEPTwoPin
