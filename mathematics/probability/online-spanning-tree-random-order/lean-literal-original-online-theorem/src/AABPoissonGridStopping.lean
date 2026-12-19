import AABPoissonTerminalTail
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid

def poissonCutScore {X : Type*} (clock : X→ℝ) (score : X→Finset X→ℝ) (a : ℝ)
    (z : X) (past : Finset X) : ℝ := if clock z<a then score z past else 0

theorem poisson_terminal_cut_is_centered {X : Type*} [DecidableEq X] [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) (clock : X→ℝ) (score : X→Finset X→ℝ)
    (a : ℝ) (k : ℕ) (x : Fin k→X) (hx : Function.Injective x) :
    poissonTerminalScore r ν clock (poissonCutScore clock score a) ⟨k,x⟩ =
      strictScoreCentered r ν clock score a (strictMarkedHistory clock x a) := by
  unfold poissonTerminalScore strictScoreCentered
  dsimp only
  congr 1
  · rw [strictScoreSum_beforeJump clock score x hx]
    rfl
  · unfold strictScoreCompensator
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro z
    by_cases hz : clock z<a
    · simp [poissonCutScore,hz,strictMarkedHistory_filter_nested clock x hz.le]
    · simp [poissonCutScore,hz]

def gridRunningPoissonScore {X : Type*} [DecidableEq X] [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) (clock : X→ℝ) (score : X→Finset X→ℝ)
    {K : ℕ} (τ : Fin K→ℝ) (ε : ℝ) (z : X) (past : Finset X) : ℝ :=
  if ∀ i : Fin K, τ i ≤ clock z →
      ‖strictScoreCentered r ν clock score (τ i) (past.filter (fun y => clock y < τ i))‖ < ε
  then score z past else 0

theorem gridRunningPoissonScore_first_crossing {X : Type*} [DecidableEq X] [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) (clock : X→ℝ) (score : X→Finset X→ℝ)
    {K : ℕ} (τ : Fin K→ℝ) (ε : ℝ) {k : ℕ} (x : Fin k→X) (a : ℝ)
    (hbefore : ∀ i : Fin K, τ i<a →
      ‖strictScoreCentered r ν clock score (τ i) (strictMarkedHistory clock x (τ i))‖ < ε)
    (hfirst : ∃ i : Fin K, τ i=a ∧
      ε ≤ ‖strictScoreCentered r ν clock score a (strictMarkedHistory clock x a)‖)
    (z : X) :
    gridRunningPoissonScore r ν clock score τ ε z (strictMarkedHistory clock x (clock z)) =
      poissonCutScore clock score a z (strictMarkedHistory clock x (clock z)) := by
  classical
  unfold gridRunningPoissonScore poissonCutScore
  by_cases hz : clock z<a
  · rw [if_pos hz,if_pos]
    intro i hi
    rw [strictMarkedHistory_filter_nested clock x hi]
    exact hbefore i (hi.trans_lt hz)
  · rw [if_neg hz,if_neg]
    rintro H
    obtain ⟨i,hi,hcross⟩ := hfirst
    have hil : τ i≤clock z := hi.trans_le (le_of_not_gt hz)
    have hs := H i hil
    rw [strictMarkedHistory_filter_nested clock x hil,hi] at hs
    exact (not_lt_of_ge hcross) hs

theorem gridRunningPoissonScore_terminal_first_crossing {X : Type*} [DecidableEq X] [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) (clock : X→ℝ) (score : X→Finset X→ℝ)
    {K : ℕ} (τ : Fin K→ℝ) (ε : ℝ) {k : ℕ} (x : Fin k→X) (hx : Function.Injective x) (a : ℝ)
    (hbefore : ∀ i : Fin K, τ i<a →
      ‖strictScoreCentered r ν clock score (τ i) (strictMarkedHistory clock x (τ i))‖ < ε)
    (hfirst : ∃ i : Fin K, τ i=a ∧
      ε ≤ ‖strictScoreCentered r ν clock score a (strictMarkedHistory clock x a)‖) :
    ε ≤ ‖poissonTerminalScore r ν clock (gridRunningPoissonScore r ν clock score τ ε) ⟨k,x⟩‖ := by
  have h := gridRunningPoissonScore_first_crossing r ν clock score τ ε x a hbefore hfirst
  have he : poissonTerminalScore r ν clock (gridRunningPoissonScore r ν clock score τ ε) ⟨k,x⟩ =
      poissonTerminalScore r ν clock (poissonCutScore clock score a) ⟨k,x⟩ := by
    unfold poissonTerminalScore
    dsimp only
    simp_rw [h]
  rw [he,poisson_terminal_cut_is_centered r ν clock score a k x hx]
  exact hfirst.choose_spec.2

#print axioms gridRunningPoissonScore_terminal_first_crossing
end AABFluid
