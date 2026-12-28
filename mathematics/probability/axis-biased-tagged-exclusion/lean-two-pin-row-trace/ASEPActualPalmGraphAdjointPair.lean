import ASEPActualPalmSemigroupCylinderCore
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCylinderLpInner (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    inner ℂ (actualPalmCylinderLp V u hU) (actualPalmCylinderLp W v hV)=actualCylinderCoefficientInner u v:=by
  rw [lp.inner_eq_tsum]
  unfold actualCylinderCoefficientInner
  apply tsum_congr
  intro B
  change inner ℂ (u B) (v B)=star (u B)*v B
  rw [RCLike.inner_apply]
  change v B * star (u B)=star (u B)*v B
  ring

theorem actualPalmCylinderLpAdjoint (ρ:ℝ) (p:Fin 4→ℝ) (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    inner ℂ (actualPalmCylinderLp V u hU) (actualPalmCylinderGeneratorLp ρ p W v hV)=
      inner ℂ (actualPalmCylinderGeneratorLp ρ (actualPalmReflectRate p) V u hU) (actualPalmCylinderLp W v hV):=by
  unfold actualPalmCylinderGeneratorLp
  rw [actualPalmCylinderLpInner,actualPalmCylinderLpInner,←actualPalmReflectedGeneratorRate]
  exact actualPalmCylinderGeneratorAdjoint ρ p V W u v hU hV

theorem actualPalmCylinderGraphAdjointPair (ρ:ℝ) (p:Fin 4→ℝ)
    (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈actualPalmCylinderGraph ρ (actualPalmReflectRate p))
    (hb:b∈actualPalmCylinderGraph ρ p):
    inner ℂ a.1 b.2=inner ℂ a.2 b.1:=by
  unfold actualPalmCylinderGraph at ha hb
  induction ha using Submodule.span_induction with
  | mem a ha=>
    obtain ⟨V,u,hU,rfl⟩:=ha
    induction hb using Submodule.span_induction with
    | mem b hb=>
      obtain ⟨W,v,hV,rfl⟩:=hb
      exact actualPalmCylinderLpAdjoint ρ p V W u v hU hV
    | zero=>simp
    | add x y hx hy ihx ihy=>simp [inner_add_right,ihx,ihy]
    | smul c x hx ih=>simp [inner_smul_right,ih]
  | zero=>simp
  | add x y hx hy ihx ihy=>simp [inner_add_left,ihx,ihy]
  | smul c x hx ih=>simp [inner_smul_left,ih]

theorem actualPalmClosedCylinderGraphAdjointPair (ρ:ℝ) (p:Fin 4→ℝ)
    (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ (actualPalmReflectRate p)).topologicalClosure)
    (hb:b∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    inner ℂ a.1 b.2=inner ℂ a.2 b.1:=by
  have h1:∀x∈actualPalmCylinderGraph ρ (actualPalmReflectRate p),inner ℂ x.1 b.2=inner ℂ x.2 b.1:=by
    intro x hx
    have hs:IsClosed {y:GlobalCloudL2×GlobalCloudL2|inner ℂ x.1 y.2=inner ℂ x.2 y.1}:=
      isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)
    apply closure_minimal _ hs hb
    intro y hy
    exact actualPalmCylinderGraphAdjointPair ρ p x y hx hy
  have hs:IsClosed {x:GlobalCloudL2×GlobalCloudL2|inner ℂ x.1 b.2=inner ℂ x.2 b.1}:=
    isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
  exact closure_minimal h1 hs ha

#print axioms actualPalmCylinderLpAdjoint
#print axioms actualPalmCylinderGraphAdjointPair
#print axioms actualPalmClosedCylinderGraphAdjointPair
end
end ASEPTwoPin
