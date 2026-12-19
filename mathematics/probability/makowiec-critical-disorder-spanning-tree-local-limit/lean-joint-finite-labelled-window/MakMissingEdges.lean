import MakProjectionRemoval
import MakDegreeCutNetwork
open MeasureTheory Set Filter
open scoped ENNReal
namespace MakWindow
variable {Ω V I : Type*} [MeasurableSpace Ω] [DecidableEq V] [Fintype I]

open Classical in
/-- Removed slots are set to an arbitrary value, e.g. zero, in the local
truncated polynomial observation. Only genuinely retained observed slots
meet the resolvent PSD inequality; slots missing because of the degree
cutoff are charged separately. -/
theorem good_window_kernel_compare {μ : Measure Ω}
    (Q Q' : Ω→I→I→ℝ) (good : Ω→Prop)
    (B B₂ : Ω→V→Finset V) (root : Ω→V) (slot : Ω→I→V)
    (err : Ω→V→ℝ≥0∞)
    (h : WindowVisibility μ Q (fun ω => if good ω then Q' ω else Q ω) B B₂ root slot err)
    (M : ℕ) {t : ℝ} (ht : 0<t) :
    μ {ω | t≤dist (Q ω) (Q' ω)} ≤ μ {ω | ¬good ω} +
      (μ {ω | M < (B₂ ω (root ω)).card} +
        (M:ℝ≥0∞)*((∫⁻ ω,err ω (root ω) ∂μ)/ENNReal.ofReal t)) := by
  classical
  let A := {ω | t≤dist (Q ω) (Q' ω)}
  let U := {ω | ¬good ω}
  let W := {ω | t≤dist (Q ω) ((fun ω => if good ω then Q' ω else Q ω) ω)}
  have hSub : A⊆U∪W := by
    intro ω hω
    by_cases hg : good ω
    · exact Or.inr (by simpa [A,W,hg] using hω)
    · exact Or.inl hg
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add_left (h.measure_bound M ht) _))

theorem missing_observed_edge_high_degree {E : Type*} [DecidableEq E]
    (N : WiredTransfer.Network V E) (low : E→Prop) (d : V→ℕ) (D : ℕ)
    (B : Finset V) (obs : I→E)
    (hLow : ∀ i,low (obs i)) (hB : ∀ i, N.head (obs i)∈B ∧ N.tail (obs i)∈B)
    (hMissing : ¬∀ i, degreeKeep N low d D (obs i)) :
    ∃ v∈B, D<d v := by
  classical
  push_neg at hMissing
  obtain ⟨i,h⟩ := hMissing
  by_cases hHead : d (N.head (obs i))≤D
  · refine ⟨N.tail (obs i),(hB i).2,lt_of_not_ge ?_⟩
    exact fun hTail => h ⟨hLow i,hHead,hTail⟩
  · exact ⟨N.head (obs i),(hB i).1,lt_of_not_ge hHead⟩
open Classical in
theorem good_window_kernel_compare_rev {μ : Measure Ω}
    (Q Q' : Ω→I→I→ℝ) (good : Ω→Prop)
    (B B₂ : Ω→V→Finset V) (root : Ω→V) (slot : Ω→I→V)
    (err : Ω→V→ℝ≥0∞)
    (h : WindowVisibility μ (fun ω => if good ω then Q' ω else Q ω) Q B B₂ root slot err)
    (M : ℕ) {t : ℝ} (ht : 0<t) :
    μ {ω | t≤dist (Q ω) (Q' ω)} ≤ μ {ω | ¬good ω} +
      (μ {ω | M < (B₂ ω (root ω)).card} +
        (M:ℝ≥0∞)*((∫⁻ ω,err ω (root ω) ∂μ)/ENNReal.ofReal t)) := by
  classical
  let A := {ω | t≤dist (Q ω) (Q' ω)}
  let U := {ω | ¬good ω}
  let W := {ω | t≤dist ((fun ω => if good ω then Q' ω else Q ω) ω) (Q ω)}
  have hSub : A⊆U∪W := by
    intro ω hω
    by_cases hg : good ω
    · exact Or.inr (by simpa [A,W,hg,dist_comm (Q' ω) (Q ω)] using hω)
    · exact Or.inl hg
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add_left (h.measure_bound M ht) _))

end MakWindow
