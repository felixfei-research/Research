import BoseTimeNull
import BoseCutoffMonotone
import BoseDysonSum

open Set MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Operator
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1000000

abbrev MarkShape := Σ n : ℕ, Fin n → Bool
abbrev BondHistory := Σ s : MarkShape, Times s.1

theorem measurable_history_mk (s : MarkShape) : Measurable (fun x : Times s.1 => (⟨s,x⟩ : BondHistory)) :=
  measurable_iff_comap_le.mpr (MeasurableSpace.comap_le_iff_le_map.mpr (iInf_le _ s))

def bondMeasure : Measure BondHistory :=
  Measure.sum fun s : MarkShape =>
    Measure.map (fun x : Times s.1 => (⟨s,x⟩ : BondHistory)) ((volume : Measure (Times s.1)).restrict (timeSimplex s.1 1))

def joinTimes (a b : BondHistory) : Times (a.1.1+b.1.1) :=
  Sum.elim a.2 b.2 ∘ (finSumFinEquiv : Fin a.1.1 ⊕ Fin b.1.1 ≃ Fin (a.1.1+b.1.1)).symm

def joinEventsOn (a b : BondHistory) (p : Equiv.Perm (Fin (a.1.1+b.1.1))) : List Event :=
  List.ofFn fun k =>
    match (finSumFinEquiv : Fin a.1.1 ⊕ Fin b.1.1 ≃ Fin (a.1.1+b.1.1)).symm (p k) with
    | .inl i => ⟨a.2 i,true,a.1.2 i⟩
    | .inr j => ⟨b.2 j,false,b.1.2 j⟩

def bondKernel (Q : ℕ) (β U μ J : ℝ) (a b : BondHistory) : ℝ :=
  if Function.Injective (joinTimes a b) then
    pathKernel Q β U μ J (joinEventsOn a b (Tuple.sort (joinTimes a b)))
  else 0

theorem bondKernel_nn (Q : ℕ) (β U μ J : ℝ) (a b : BondHistory) :
    0 ≤ bondKernel Q β U μ J a b := by
  unfold bondKernel
  split
  · exact kernel_nonneg ..
  · exact le_rfl

theorem bondKernel_monotone (β U μ J : ℝ) (a b : BondHistory) :
    Monotone fun Q => bondKernel Q β U μ J a b := by
  intro Q R h
  unfold bondKernel
  split
  · exact kernel_cutoff_monotone β U μ J _ h
  · exact le_rfl

def infiniteBondKernel (β U μ J : ℝ) (a b : BondHistory) : ℝ≥0∞ :=
  ⨆ Q : ℕ, ENNReal.ofReal (bondKernel Q β U μ J a b)

theorem marked_measure_eval (s : MarkShape) :
    MeasurePreserving (fun x : Times s.1 => (⟨s,x⟩ : BondHistory))
      ((volume : Measure (Times s.1)).restrict (timeSimplex s.1 1))
      (Measure.map (fun x : Times s.1 => (⟨s,x⟩ : BondHistory)) ((volume : Measure (Times s.1)).restrict (timeSimplex s.1 1))) :=
  ⟨measurable_history_mk s,rfl⟩

end BoseTransfer
