import LiebActualPositiveBContinuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Strong closure of the actual weak (tested L²) derivative graph.
This is the closure step needed when passing from regularized factors
to the original H¹ expressions. Test vectors are the intended smooth
compactly supported values and partial derivatives, supplied in L².
No equality with a physically specified test class or boundary trace
identification is assumed. H¹₀ is represented by the closed linear
span/closure of the smooth test-core pairs, not by vanishing merely
almost everywhere outside an arbitrary open domain. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
noncomputable section

set_option maxHeartbeats 1200000
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {X G T : Type*} [MeasurableSpace X]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
variable (μ : Measure X)

abbrev L2State := Lp G 2 μ
abbrev SobolevJet (d : ℕ) := (L2State (G:=G) μ)×(Fin d→L2State (G:=G) μ)

def weakDerivativePairing {d : ℕ}
    (value : T→L2State (G:=G) μ) (derivative : Fin d→T→L2State (G:=G) μ)
    (j : Fin d) (φ : T) : SobolevJet (G:=G) μ d→L[ℝ]ℝ :=
  (innerSL ℝ (derivative j φ)).comp (ContinuousLinearMap.fst ℝ _ _)+
    (innerSL ℝ (value φ)).comp ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))

def actualWeakSobolevGraph {d : ℕ} (value : T→L2State (G:=G) μ)
    (derivative : Fin d→T→L2State (G:=G) μ) : Submodule ℝ (SobolevJet (G:=G) μ d) :=
  ⨅ j : Fin d,⨅ φ : T,LinearMap.ker (weakDerivativePairing μ value derivative j φ).toLinearMap

theorem actual_weak_sobolev_graph_membership {d : ℕ} (value : T→L2State (G:=G) μ)
    (derivative : Fin d→T→L2State (G:=G) μ) (z : SobolevJet (G:=G) μ d) :
    z∈actualWeakSobolevGraph μ value derivative ↔
      ∀ j φ,⟪derivative j φ,z.1⟫+⟪value φ,z.2 j⟫=0 := by
  simp [actualWeakSobolevGraph,weakDerivativePairing]

theorem actual_weak_sobolev_graph_closed {d : ℕ} (value : T→L2State (G:=G) μ)
    (derivative : Fin d→T→L2State (G:=G) μ) :
    IsClosed (actualWeakSobolevGraph μ value derivative : Set (SobolevJet (G:=G) μ d)) := by
  unfold actualWeakSobolevGraph
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun j=>isClosed_iInter fun φ=>
    ContinuousLinearMap.isClosed_ker (weakDerivativePairing μ value derivative j φ)

theorem actual_weak_sobolev_strong_graph_limit {d : ℕ}
    (value : T→L2State (G:=G) μ) (derivative : Fin d→T→L2State (G:=G) μ)
    (u : ℕ→L2State (G:=G) μ) (du : ℕ→Fin d→L2State (G:=G) μ)
    (u0 : L2State (G:=G) μ) (du0 : Fin d→L2State (G:=G) μ)
    (hu : Tendsto u atTop (𝓝 u0))
    (hdu : ∀ j,Tendsto (fun n=>du n j) atTop (𝓝 (du0 j)))
    (hWeak : ∀ n j φ,⟪derivative j φ,u n⟫+⟪value φ,du n j⟫=0) :
    ∀ j φ,⟪derivative j φ,u0⟫+⟪value φ,du0 j⟫=0 := by
  have hJ : Tendsto (fun n=>((u n,du n) : SobolevJet (G:=G) μ d)) atTop (𝓝 (u0,du0)) :=
    hu.prodMk_nhds (tendsto_pi_nhds.mpr hdu)
  have hMem (n) : ((u n,du n) : SobolevJet (G:=G) μ d) ∈ actualWeakSobolevGraph μ value derivative :=
    (actual_weak_sobolev_graph_membership μ value derivative _).2 (hWeak n)
  exact (actual_weak_sobolev_graph_membership μ value derivative _).1
    ((actual_weak_sobolev_graph_closed μ value derivative).mem_of_tendsto hJ
      (Filter.Eventually.of_forall hMem))

def actualH1ZeroGraph {d : ℕ} (core : Set (SobolevJet (G:=G) μ d)) :
    Submodule ℝ (SobolevJet (G:=G) μ d) :=
  (Submodule.span ℝ core).topologicalClosure

theorem actual_h1zero_closed_in_weak_graph {d : ℕ}
    (value : T→L2State (G:=G) μ) (derivative : Fin d→T→L2State (G:=G) μ)
    (core : Set (SobolevJet (G:=G) μ d))
    (hCore : core⊆actualWeakSobolevGraph μ value derivative) :
    IsClosed (actualH1ZeroGraph μ core : Set (SobolevJet (G:=G) μ d)) ∧
      actualH1ZeroGraph μ core≤actualWeakSobolevGraph μ value derivative := by
  refine ⟨Submodule.isClosed_topologicalClosure _,?_⟩
  apply Submodule.topologicalClosure_minimal (Submodule.span ℝ core) (Submodule.span_le.mpr hCore)
  exact actual_weak_sobolev_graph_closed μ value derivative

theorem actual_h1zero_strong_approximation {d : ℕ}
    (core : Set (SobolevJet (G:=G) μ d))
    (u : ℕ→SobolevJet (G:=G) μ d) (u0 : SobolevJet (G:=G) μ d)
    (h : Tendsto u atTop (𝓝 u0))
    (hCore : ∀ n,u n∈actualH1ZeroGraph μ core) :
    u0∈actualH1ZeroGraph μ core :=
  (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h (Filter.Eventually.of_forall hCore)

#print axioms actual_weak_sobolev_graph_membership
#print axioms actual_weak_sobolev_graph_closed
#print axioms actual_weak_sobolev_strong_graph_limit
#print axioms actual_h1zero_closed_in_weak_graph
#print axioms actual_h1zero_strong_approximation
end
end LiebFiniteSpinSewing
