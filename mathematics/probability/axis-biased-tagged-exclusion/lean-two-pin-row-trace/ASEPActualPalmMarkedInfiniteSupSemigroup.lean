import ASEPActualPalmMarkedAllTimeClosureLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmMarkedInfiniteSupStep (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmMarkedSupClosure):actualPalmMarkedSupClosure:=
  ⟨(actualPalmMarkedAllTimeClosureLimit p hp F F.property t ht).choose,
    (actualPalmMarkedAllTimeClosureLimit p hp F F.property t ht).choose_spec.1⟩

theorem actualPalmMarkedInfiniteSupStepLimit (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmMarkedSupClosure):
    Tendsto (fun n:ℕ=>actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F) atTop
      (𝓝 ((actualPalmMarkedInfiniteSupStep p hp t ht F):ActualPalmMarkedBoundedObservable)):=
  (actualPalmMarkedAllTimeClosureLimit p hp F F.property t ht).choose_spec.2

theorem actualPalmMarkedInfiniteSupStepAddTime (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u) (F:actualPalmMarkedSupClosure):
    actualPalmMarkedInfiniteSupStep p hp (t+u) (add_nonneg ht hu) F=
      actualPalmMarkedInfiniteSupStep p hp t ht (actualPalmMarkedInfiniteSupStep p hp u hu F):=by
  apply Subtype.ext
  have h1:=actualPalmMarkedInfiniteSupStepLimit p hp u hu F
  have h2:=actualPalmMarkedInfiniteSupStepLimit p hp t ht (actualPalmMarkedInfiniteSupStep p hp u hu F)
  have h3:=actualPalmMarkedCutoffCompositionLimit p hp t ht _ _ _ h1 h2
  have h:=actualPalmMarkedInfiniteSupStepLimit p hp (t+u) (add_nonneg ht hu) F
  simp only [actualPalmMarkedBoundedFiniteSemigroupAdd,ContinuousLinearMap.mul_apply] at h
  exact tendsto_nhds_unique h h3

theorem actualPalmMarkedInfiniteSupStepContract (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmMarkedSupClosure):
    ‖actualPalmMarkedInfiniteSupStep p hp t ht F‖≤‖F‖:=by
  have h:=actualPalmMarkedInfiniteSupStepLimit p hp t ht F
  exact le_of_tendsto h.norm (Filter.Eventually.of_forall fun n=>actualPalmMarkedBoundedFiniteSemigroupContract p hp _ t ht F)

def actualPalmMarkedInfiniteSupSemigroup (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t): actualPalmMarkedSupClosure→L[ℂ]actualPalmMarkedSupClosure:=
  (LinearMap.mkContinuous {
    toFun:=actualPalmMarkedInfiniteSupStep p hp t ht
    map_add':=by
      intro F G
      apply Subtype.ext
      have hf:=actualPalmMarkedInfiniteSupStepLimit p hp t ht F
      have hg:=actualPalmMarkedInfiniteSupStepLimit p hp t ht G
      have hfg:=actualPalmMarkedInfiniteSupStepLimit p hp t ht (F+G)
      simp only [Submodule.coe_add,map_add] at hfg
      exact tendsto_nhds_unique hfg (hf.add hg)
    map_smul':=by
      intro c F
      apply Subtype.ext
      have hf:=actualPalmMarkedInfiniteSupStepLimit p hp t ht F
      have hcf:=actualPalmMarkedInfiniteSupStepLimit p hp t ht (c • F)
      simp only [Submodule.coe_smul,map_smul] at hcf
      exact tendsto_nhds_unique hcf (hf.const_smul c)
  } 1 (fun F=>by simpa only [one_mul] using actualPalmMarkedInfiniteSupStepContract p hp t ht F))

theorem actualPalmMarkedInfiniteSupSemigroupAdd (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    actualPalmMarkedInfiniteSupSemigroup p hp (t+u) (add_nonneg ht hu)=
      actualPalmMarkedInfiniteSupSemigroup p hp t ht * actualPalmMarkedInfiniteSupSemigroup p hp u hu:=by
  apply ContinuousLinearMap.ext
  intro F
  exact actualPalmMarkedInfiniteSupStepAddTime p hp t u ht hu F

#print axioms actualPalmMarkedInfiniteSupStepLimit
#print axioms actualPalmMarkedInfiniteSupStepAddTime
#print axioms actualPalmMarkedInfiniteSupStepContract
#print axioms actualPalmMarkedInfiniteSupSemigroup
#print axioms actualPalmMarkedInfiniteSupSemigroupAdd
end
end ASEPTwoPin
