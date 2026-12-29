import ASEPFiniteRangeAllTimeClosureLimit
import ASEPActualPalmInfiniteSupSemigroup
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeInfiniteSupStep (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):actualPalmCylinderSupClosure:=
  ⟨(asepFiniteRangeAllTimeClosureLimit ρ hρ hρ1 D p hp F F.property t ht).choose,
    (asepFiniteRangeAllTimeClosureLimit ρ hρ hρ1 D p hp F F.property t ht).choose_spec.1⟩

theorem asepFiniteRangeInfiniteSupStepLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    Tendsto (fun n:ℕ=>asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F) atTop
      (𝓝 ((asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F):ActualPalmBoundedObservable)):=
  (asepFiniteRangeAllTimeClosureLimit ρ hρ hρ1 D p hp F F.property t ht).choose_spec.2

theorem asepFiniteRangeInfiniteSupStepAddTime (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u) (F:actualPalmCylinderSupClosure):
    asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp (t+u) (add_nonneg ht hu) F=
      asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht (asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp u hu F):=by
  apply Subtype.ext
  have h1:=asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp u hu F
  have h2:=asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht (asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp u hu F)
  have h3:=asepFiniteRangeCutoffCompositionLimit D p hp t ht _ _ _ h1 h2
  have h:=asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp (t+u) (add_nonneg ht hu) F
  simp only [asepFiniteRangeBoundedFiniteSemigroupAdd,ContinuousLinearMap.mul_apply] at h
  exact tendsto_nhds_unique h h3

theorem asepFiniteRangeInfiniteSupStepContract (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    ‖asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F‖≤‖F‖:=by
  have h:=asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht F
  exact le_of_tendsto h.norm (Filter.Eventually.of_forall fun n=>asepFiniteRangeBoundedFiniteSemigroupContract D p hp _ t ht F)

def asepFiniteRangeInfiniteSupSemigroup (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t): actualPalmCylinderSupClosure→L[ℂ]actualPalmCylinderSupClosure:=
  (LinearMap.mkContinuous {
    toFun:=asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht
    map_add':=by
      intro F G
      apply Subtype.ext
      have hf:=asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht F
      have hg:=asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht G
      have hfg:=asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht (F+G)
      simp only [Submodule.coe_add,map_add] at hfg
      exact tendsto_nhds_unique hfg (hf.add hg)
    map_smul':=by
      intro c F
      apply Subtype.ext
      have hf:=asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht F
      have hcf:=asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht (c • F)
      simp only [Submodule.coe_smul,map_smul] at hcf
      exact tendsto_nhds_unique hcf (hf.const_smul c)
  } 1 (fun F=>by simpa only [one_mul] using asepFiniteRangeInfiniteSupStepContract ρ hρ hρ1 D p hp t ht F))

theorem asepFiniteRangeInfiniteSupSemigroupAdd (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp (t+u) (add_nonneg ht hu)=
      asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht * asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp u hu:=by
  apply ContinuousLinearMap.ext
  intro F
  exact asepFiniteRangeInfiniteSupStepAddTime ρ hρ hρ1 D p hp t u ht hu F

#print axioms asepFiniteRangeInfiniteSupStepLimit
#print axioms asepFiniteRangeInfiniteSupStepAddTime
#print axioms asepFiniteRangeInfiniteSupStepContract
#print axioms asepFiniteRangeInfiniteSupSemigroup
#print axioms asepFiniteRangeInfiniteSupSemigroupAdd
end
end ASEPTwoPin
