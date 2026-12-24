import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The actual continuous sample path is an a.e. measurable random
element of the compact-domain continuous map space. Dense grid
evaluations separate the paths; stock Lusin--Souslin makes the grid
map a measurable embedding, so no joint continuity in the random
variable is assumed. This is a source-only draft. -/

open Set Filter MeasureTheory

namespace CriticalRange
noncomputable section

variable {T X Ω : Type*}
variable [MetricSpace T] [CompactSpace T] [SecondCountableTopology T]
variable [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
variable [MeasurableSpace C(T, X)] [BorelSpace C(T, X)]

def densePathEvaluations (D : Set T) (f : C(T, X)) (t : D) : X :=
  f t

theorem dense_path_evaluations_measurableEmbedding (D : Set T)
    (hDcount : D.Countable) (hDense : Dense D) :
    MeasurableEmbedding (densePathEvaluations (X := X) D) := by
  letI : Countable D := hDcount.to_subtype
  have hcont : Continuous (densePathEvaluations (X := X) D) := by
    apply continuous_pi
    intro t
    exact continuous_eval_const (t : T)
  apply hcont.measurableEmbedding
  intro f g hfg
  have hEq : EqOn (f : T → X) (g : T → X) D := by
    intro t ht
    exact congrFun hfg (⟨t,ht⟩ : D)
  exact ContinuousMap.ext fun t => congrFun
    (Continuous.ext_on hDense f.continuous g.continuous hEq) t

/-- Evaluation at all points of any fixed countable dense set suffices
for almost-everywhere measurability of the actual continuous path. -/
theorem aemeasurable_path_of_dense_grid (P : Measure Ω) (F : Ω → C(T, X))
    (D : Set T) (hDcount : D.Countable) (hDense : Dense D)
    (hEval : ∀ t ∈ D, AEMeasurable (fun ω => F ω t) P) :
    AEMeasurable F P := by
  letI : Countable D := hDcount.to_subtype
  have he := dense_path_evaluations_measurableEmbedding (X := X) D hDcount hDense
  apply he.aemeasurable_comp_iff.mp
  change AEMeasurable (fun ω (t : D) => F ω t) P
  exact aemeasurable_pi_lambda _ fun t => hEval t t.property

/-- Choose the supplied constant fallback only on the exceptional paths.
Every fixed path evaluation remains a.e. equal to the original value. -/
theorem aemeasurable_actual_continuous_path (P : Measure Ω) (x : Ω → T → X)
    (fallback : C(T, X)) (hEval : ∀ t, AEMeasurable (fun ω => x ω t) P)
    (hcont : ∀ᵐ ω ∂P, Continuous (x ω)) :
    AEMeasurable (fun ω => ContinuousMap.mkD (x ω) fallback) P := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense T
  apply aemeasurable_path_of_dense_grid P _ D hDc hDd
  intro t _
  exact (hEval t).congr (hcont.mono fun ω hω =>
    (ContinuousMap.mkD_apply_of_continuous (g := fallback) (x := t) hω).symm)

end
end CriticalRange
