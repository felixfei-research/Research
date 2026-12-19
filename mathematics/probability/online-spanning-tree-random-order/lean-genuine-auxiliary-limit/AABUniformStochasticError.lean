import AABRightContinuity

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

theorem actual_replay_MST_uniform_probability (h : ℝ) (h0 : 0 ≤ h) (h1 : h < 1)
    (n : ℕ) (hn : 0 < n) (hcard : Fintype.card E ≤ n^2)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hMn : M ≤ n)
    (hbound : ∀ e z, ‖F e z‖ ≤ A/n)
    (hcut : ∀ e a u w, M/n < w → F e (a,u,w) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal (ε^2) *
      genuineMarkedArrival E {u | ∃ a ∈ Icc 0 h, ε < ‖replayTerminalError a F u‖} ≤
        ENNReal.ofReal (A^2*M/n) := by
  let I := Option {q : ℚ // (q:ℝ) ∈ Icc 0 h}
  let d : I → ℝ := fun i => i.elim h (fun q => (q.val:ℝ))
  have hd (i : I) : d i ∈ Icc 0 h := by
    cases i with
    | none => exact ⟨h0,le_rfl⟩
    | some q => exact q.prop
  let R (S : Finset I) : Set (OfferSample E) :=
    {u | ∃ i ∈ S, ε ≤ ‖replayTerminalError (d i) F u‖}
  let m := genuineMarkedArrival E
  let V : Set (OfferSample E) := {u | ∃ a ∈ Icc 0 h, ε < ‖replayTerminalError a F u‖}
  have hsub : V ⊆ ⋃ S : Finset I,R S := by
    rintro u ⟨a,ha,he⟩
    rcases lt_or_eq_of_le ha.2 with halt | haeq
    · obtain ⟨q,hq,hqh,hqε⟩ := right_rational_witness F hF (A/n) (div_nonneg hA (Nat.cast_nonneg _))
        hbound u ha.1 halt h1 he
      let i : I := some ⟨q,ha.1.trans hq.le,hqh.le⟩
      exact mem_iUnion.mpr ⟨{i},i,Finset.mem_singleton_self _,hqε.le⟩
    · subst a
      exact mem_iUnion.mpr ⟨{none},none,Finset.mem_singleton_self _,he.le⟩
  have hMon : Monotone R := by
    intro S T hST u hu
    rcases hu with ⟨i,hi,hε⟩
    exact ⟨i,hST hi,hε⟩
  have he (S : Finset I) :
      ENNReal.ofReal (ε^2) * m (R S) ≤ ENNReal.ofReal (A^2*M/n) := by
    let U := S.image d
    have hU (a) (ha : a∈U) : a ∈ Icc 0 h := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact hd i
    have hs : R S ⊆ {u | ∃ a ∈ U, ε ≤ ‖replayTerminalError a F u‖} := by
      rintro u ⟨i,hi,hui⟩
      exact ⟨d i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hui⟩
    exact (mul_le_mul_left' (measure_mono hs) _).trans
      (actual_MST_any_finite_grid h0 h1 U hU n hn hcard F hF A M hA hM hMn hbound hcut ε hε)
  calc
    _ ≤ ENNReal.ofReal (ε^2) * m (⋃ S,R S) := mul_le_mul_left' (measure_mono hsub) _
    _ = ⨆ S, ENNReal.ofReal (ε^2) * m (R S) := by
      rw [hMon.measure_iUnion,ENNReal.mul_iSup]
    _ ≤ _ := iSup_le he

#print axioms actual_replay_MST_uniform_probability
end AABFluid
