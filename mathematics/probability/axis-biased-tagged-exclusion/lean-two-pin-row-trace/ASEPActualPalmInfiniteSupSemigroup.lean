import ASEPActualPalmAllTimeClosureLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmInfiniteSupStep (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):actualPalmCylinderSupClosure:=
  ⟨(actualPalmAllTimeClosureLimit ρ hρ hρ1 p hp F F.property t ht).choose,
    (actualPalmAllTimeClosureLimit ρ hρ hρ1 p hp F F.property t ht).choose_spec.1⟩

theorem actualPalmInfiniteSupStepLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    Tendsto (fun n:ℕ=>actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F) atTop
      (𝓝 ((actualPalmInfiniteSupStep ρ hρ hρ1 p hp t ht F):ActualPalmBoundedObservable)):=
  (actualPalmAllTimeClosureLimit ρ hρ hρ1 p hp F F.property t ht).choose_spec.2

theorem actualPalmInfiniteSupStepAddTime (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u) (F:actualPalmCylinderSupClosure):
    actualPalmInfiniteSupStep ρ hρ hρ1 p hp (t+u) (add_nonneg ht hu) F=
      actualPalmInfiniteSupStep ρ hρ hρ1 p hp t ht (actualPalmInfiniteSupStep ρ hρ hρ1 p hp u hu F):=by
  apply Subtype.ext
  have h1:=actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp u hu F
  have h2:=actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht (actualPalmInfiniteSupStep ρ hρ hρ1 p hp u hu F)
  have h3:=actualPalmCutoffCompositionLimit p hp t ht _ _ _ h1 h2
  have h:=actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp (t+u) (add_nonneg ht hu) F
  simp only [actualPalmBoundedFiniteSemigroupAdd,ContinuousLinearMap.mul_apply] at h
  exact tendsto_nhds_unique h h3

theorem actualPalmInfiniteSupStepContract (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    ‖actualPalmInfiniteSupStep ρ hρ hρ1 p hp t ht F‖≤‖F‖:=by
  have h:=actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht F
  exact le_of_tendsto h.norm (Filter.Eventually.of_forall fun n=>actualPalmBoundedFiniteSemigroupContract p hp _ t ht F)

def actualPalmInfiniteSupSemigroup (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t): actualPalmCylinderSupClosure→L[ℂ]actualPalmCylinderSupClosure:=
  (LinearMap.mkContinuous {
    toFun:=actualPalmInfiniteSupStep ρ hρ hρ1 p hp t ht
    map_add':=by
      intro F G
      apply Subtype.ext
      have hf:=actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht F
      have hg:=actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht G
      have hfg:=actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht (F+G)
      simp only [Submodule.coe_add,map_add] at hfg
      exact tendsto_nhds_unique hfg (hf.add hg)
    map_smul':=by
      intro c F
      apply Subtype.ext
      have hf:=actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht F
      have hcf:=actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht (c • F)
      simp only [Submodule.coe_smul,map_smul] at hcf
      exact tendsto_nhds_unique hcf (hf.const_smul c)
  } 1 (fun F=>by simpa only [one_mul] using actualPalmInfiniteSupStepContract ρ hρ hρ1 p hp t ht F))

theorem actualPalmInfiniteSupSemigroupAdd (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp (t+u) (add_nonneg ht hu)=
      actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht * actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp u hu:=by
  apply ContinuousLinearMap.ext
  intro F
  exact actualPalmInfiniteSupStepAddTime ρ hρ hρ1 p hp t u ht hu F

#print axioms actualPalmInfiniteSupStepLimit
#print axioms actualPalmInfiniteSupStepAddTime
#print axioms actualPalmInfiniteSupStepContract
#print axioms actualPalmInfiniteSupSemigroup
#print axioms actualPalmInfiniteSupSemigroupAdd
end
end ASEPTwoPin
