import BoseMarkReindex
import BoseDysonTrace

open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Kronecker
open Set MeasureTheory
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1100000
local instance (m n : ℕ) (p : Equiv.Perm (Fin (m+n))) : Decidable (validShuffle m n p) := Classical.propDecidable _

def physicalA (Q R : ℕ) (β U μ : ℝ) := pairDiagonalGenerator Q R β U μ
def physicalB (Q R : ℕ) (β J : ℝ) (b : Bool) :=
  (β*J) • pairedLadder Q R b

theorem physicalA_offdiag (Q R : ℕ) (β U μ : ℝ) :
    ∀ i j,i≠j → 0 ≤ physicalA Q R β U μ i j := by
  intro i j h
  simp [physicalA,pairDiagonalGenerator,Matrix.diagonal_apply_ne _ h]

theorem physicalB_nn (Q R : ℕ) (β J : ℝ) (hβJ : 0≤β*J) (b : Bool) :
    EntryNonneg (physicalB Q R β J b) := by
  intro i j
  have ha := ladder_nonneg Q b i.1 j.1
  have hb := ladder_nonneg R b i.2 j.2
  change 0 ≤ (β*J) • pairedLadder Q R b i j
  rw [smul_eq_mul]
  apply mul_nonneg hβJ
  change 0 ≤ (if b then create Q ⊗ₖ create R else annihilate Q ⊗ₖ annihilate R) i j
  cases b <;> exact mul_nonneg ha hb

def physicalMoment (Q R : ℕ) (β U μ J : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (simplexTerm (physicalA Q R β U μ) (physicalB Q R β J true + physicalB Q R β J false)
    k 1).trace

def chamberContribution (Q R : ℕ) (β U μ J : ℝ) (s t : MarkShape)
    (p : Equiv.Perm (Fin (s.1+t.1))) : ℝ≥0∞ :=
  ∫⁻ x in chamberOnSector s t p,
    ENNReal.ofReal ((pairWord Q R β U μ J 0 (joinEventsOn
      (historyPair s t x).1 (historyPair s t x).2 p)).trace)
    ∂((sectorMeasure s).prod (sectorMeasure t))

theorem sum_chamber_marks (Q R : ℕ) (β U μ J : ℝ) (hβJ : 0≤β*J) (m n : ℕ)
    (p : Equiv.Perm (Fin (m+n))) :
    (∑ ab : (Fin m → Bool) × (Fin n → Bool),
      chamberContribution Q R β U μ J ⟨m,ab.1⟩ ⟨n,ab.2⟩ p) =
    if validShuffle m n p then physicalMoment Q R β U μ J (m+n) else 0 := by
  classical
  by_cases hp : validShuffle m n p
  · rw [if_pos hp]
    let A := physicalA Q R β U μ
    let B := physicalB Q R β J
    let F (d : Fin (m+n) → Bool) :=
      ∫⁻ y in timeSimplex (m+n) 1, ENNReal.ofReal (markedTimeWord A B (m+n) 1 y d).trace
    have E (ab : (Fin m → Bool) × (Fin n → Bool)) :
        chamberContribution Q R β U μ J ⟨m,ab.1⟩ ⟨n,ab.2⟩ p = F (markDirection m n p ab) := by
      unfold chamberContribution
      simp only [historyPair]
      simp_rw [paired_reindexed Q R β U μ J (⟨m,ab.1⟩ : MarkShape) (⟨n,ab.2⟩ : MarkShape) p]
      exact chamberOnSector_reindex ⟨m,ab.1⟩ ⟨n,ab.2⟩ p hp (fun y => ENNReal.ofReal (markedTimeWord A B _ 1 y (markDirection m n p ab)).trace)
    simp_rw [E]
    rw [Equiv.sum_comp]
    unfold F physicalMoment
    rw [sum_marked_trace_integral A B (physicalA_offdiag Q R β U μ) (physicalB_nn Q R β J hβJ),
      trace_simplex_integral A _ (physicalA_offdiag Q R β U μ)]
    · intro i j
      exact add_nonneg (physicalB_nn Q R β J hβJ true i j) (physicalB_nn Q R β J hβJ false i j)
    · exact zero_le_one
    · exact zero_le_one
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro ab hab
    unfold chamberContribution
    rw [invalid_chamber_null (⟨m,ab.1⟩ : MarkShape) (⟨n,ab.2⟩ : MarkShape) p hp,lintegral_zero_measure]

end BoseTransfer
