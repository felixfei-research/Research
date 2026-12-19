import AABMaximalGrid
import Mathlib.Data.Finset.Sort

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

theorem actual_MST_any_finite_grid {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1)
    (S : Finset ℝ) (hS : ∀ a ∈ S, a ∈ Icc 0 h)
    (n : ℕ) (hn : 0 < n) (hcard : Fintype.card E ≤ n^2)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hMn : M ≤ n)
    (hbound : ∀ e z, ‖F e z‖ ≤ A/n)
    (hcut : ∀ e a u w, M/n < w → F e (a,u,w) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal (ε^2) *
      genuineMarkedArrival E {u | ∃ a ∈ S, ε ≤ ‖replayTerminalError a F u‖} ≤
        ENNReal.ofReal (A^2*M/n) := by
  let emb := S.orderEmbOfFin (rfl : S.card = S.card)
  let τ (i : ℕ) : ℝ := if hi : i < S.card then emb ⟨i,hi⟩ else h
  have hτ : Monotone τ := by
    intro i j hij
    by_cases hi : i < S.card <;> by_cases hj : j < S.card
    · simpa [τ,hi,hj] using emb.monotone (show (⟨i,hi⟩ : Fin S.card) ≤ ⟨j,hj⟩ from hij)
    · simpa [τ,hi,hj] using (hS _ (S.orderEmbOfFin_mem rfl ⟨i,hi⟩)).2
    · exact False.elim (hi (lt_of_le_of_lt hij hj))
    · simp [τ,hi,hj]
  have hτ0 (i : ℕ) : 0 ≤ τ i := by
    by_cases hi : i < S.card
    · simpa [τ,hi] using (hS _ (S.orderEmbOfFin_mem rfl ⟨i,hi⟩)).1
    · simpa [τ,hi] using h0
  have hτ1 (i : ℕ) : τ i < 1 := by
    by_cases hi : i < S.card
    · simpa [τ,hi] using (hS _ (S.orderEmbOfFin_mem rfl ⟨i,hi⟩)).2.trans_lt h1
    · simpa [τ,hi] using h1
  have hsub :
      {u | ∃ a ∈ S, ε ≤ ‖replayTerminalError a F u‖} ⊆
      {u | ∃ i ≤ S.card, ε ≤ ‖replayTerminalError (τ i) F u‖} := by
    rintro u ⟨a,ha,he⟩
    have hr : a ∈ Set.range emb := by rwa [show Set.range emb = S from S.range_orderEmbOfFin rfl]
    obtain ⟨i,rfl⟩ := hr
    exact ⟨i.val,i.isLt.le,by simpa [τ,i.isLt] using he⟩
  exact (mul_le_mul_left' (measure_mono hsub) _).trans
    (actual_replay_MST_grid_maximal τ hτ hτ0 hτ1 S.card n hn hcard F hF A M hA hM hMn hbound hcut ε hε)

#print axioms actual_MST_any_finite_grid
end AABFluid
