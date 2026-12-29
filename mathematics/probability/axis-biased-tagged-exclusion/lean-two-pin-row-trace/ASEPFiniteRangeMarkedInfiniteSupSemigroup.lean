import ASEPFiniteRangeMarkedAllTimeClosureLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeMarkedInfiniteSupStep (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:(asepFiniteRangeMarkedSupClosure D)):(asepFiniteRangeMarkedSupClosure D):=
  ⟨(asepFiniteRangeMarkedAllTimeClosureLimit D p hp F F.property t ht).choose,
    (asepFiniteRangeMarkedAllTimeClosureLimit D p hp F F.property t ht).choose_spec.1⟩

theorem asepFiniteRangeMarkedInfiniteSupStepLimit (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:(asepFiniteRangeMarkedSupClosure D)):
    Tendsto (fun n:ℕ=>asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F) atTop
      (𝓝 ((asepFiniteRangeMarkedInfiniteSupStep D p hp t ht F):ASEPFiniteRangeMarkedBoundedObservable D)):=
  (asepFiniteRangeMarkedAllTimeClosureLimit D p hp F F.property t ht).choose_spec.2

theorem asepFiniteRangeMarkedInfiniteSupStepAddTime (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u) (F:(asepFiniteRangeMarkedSupClosure D)):
    asepFiniteRangeMarkedInfiniteSupStep D p hp (t+u) (add_nonneg ht hu) F=
      asepFiniteRangeMarkedInfiniteSupStep D p hp t ht (asepFiniteRangeMarkedInfiniteSupStep D p hp u hu F):=by
  apply Subtype.ext
  have h1:=asepFiniteRangeMarkedInfiniteSupStepLimit D p hp u hu F
  have h2:=asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht (asepFiniteRangeMarkedInfiniteSupStep D p hp u hu F)
  have h3:=asepFiniteRangeMarkedCutoffCompositionLimit D p hp t ht _ _ _ h1 h2
  have h:=asepFiniteRangeMarkedInfiniteSupStepLimit D p hp (t+u) (add_nonneg ht hu) F
  simp only [asepFiniteRangeMarkedBoundedFiniteSemigroupAdd,ContinuousLinearMap.mul_apply] at h
  exact tendsto_nhds_unique h h3

theorem asepFiniteRangeMarkedInfiniteSupStepContract (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:(asepFiniteRangeMarkedSupClosure D)):
    ‖asepFiniteRangeMarkedInfiniteSupStep D p hp t ht F‖≤‖F‖:=by
  have h:=asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F
  exact le_of_tendsto h.norm (Filter.Eventually.of_forall fun n=>asepFiniteRangeMarkedBoundedFiniteSemigroupContract D p hp _ t ht F)

def asepFiniteRangeMarkedInfiniteSupSemigroup (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t): (asepFiniteRangeMarkedSupClosure D)→L[ℂ](asepFiniteRangeMarkedSupClosure D):=
  (LinearMap.mkContinuous {
    toFun:=asepFiniteRangeMarkedInfiniteSupStep D p hp t ht
    map_add':=by
      intro F G
      apply Subtype.ext
      have hf:=asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F
      have hg:=asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht G
      have hfg:=asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht (F+G)
      simp only [Submodule.coe_add,map_add] at hfg
      exact tendsto_nhds_unique hfg (hf.add hg)
    map_smul':=by
      intro c F
      apply Subtype.ext
      have hf:=asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F
      have hcf:=asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht (c • F)
      simp only [Submodule.coe_smul,map_smul] at hcf
      exact tendsto_nhds_unique hcf (hf.const_smul c)
  } 1 (fun F=>by simpa only [one_mul] using asepFiniteRangeMarkedInfiniteSupStepContract D p hp t ht F))

theorem asepFiniteRangeMarkedInfiniteSupSemigroupAdd (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    asepFiniteRangeMarkedInfiniteSupSemigroup D p hp (t+u) (add_nonneg ht hu)=
      asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht * asepFiniteRangeMarkedInfiniteSupSemigroup D p hp u hu:=by
  apply ContinuousLinearMap.ext
  intro F
  exact asepFiniteRangeMarkedInfiniteSupStepAddTime D p hp t u ht hu F

#print axioms asepFiniteRangeMarkedInfiniteSupStepLimit
#print axioms asepFiniteRangeMarkedInfiniteSupStepAddTime
#print axioms asepFiniteRangeMarkedInfiniteSupStepContract
#print axioms asepFiniteRangeMarkedInfiniteSupSemigroup
#print axioms asepFiniteRangeMarkedInfiniteSupSemigroupAdd
end
end ASEPTwoPin
