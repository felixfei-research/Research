import XuGaussianOrdering
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace XuLargeN

def gridMeet {Ω : Type*} (E : ℕ → Set Ω) (s : Finset ℕ) : Set Ω :=
  ⋂ j ∈ s, E j

theorem fixed_grid_subset_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (q : ℝ≥0∞)
    (hcond : ∀ j (s : Finset ℕ), (∀ i ∈ s, i < j) →
      μ (E j ∩ gridMeet E s) ≤ q * μ (gridMeet E s)) :
    ∀ s : Finset ℕ, μ (gridMeet E s) ≤ q^s.card := by
  intro s
  refine Finset.induction_on_max s ?_ ?_
  · simp [gridMeet]
  · intro j s hs ih
    have hjs : j ∉ s := fun hj => (lt_irrefl j (hs j hj))
    have he : gridMeet E (insert j s) = E j ∩ gridMeet E s := by
      ext ω; simp [gridMeet, Finset.mem_insert]
    rw [he,Finset.card_insert_of_notMem hjs,pow_succ']
    exact (hcond j s hs).trans (mul_le_mul_left' ih _)

def atLeastGrid {Ω : Type*} (E : ℕ → Set Ω) (m k : ℕ) : Set Ω :=
  {ω | ∃ s : Finset ℕ, s ⊆ Finset.range m ∧ k ≤ s.card ∧ ω ∈ gridMeet E s}

theorem many_grid_hits_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (q : ℝ≥0∞) (hq : q ≤ 1)
    (hcond : ∀ j (s : Finset ℕ), (∀ i ∈ s, i < j) →
      μ (E j ∩ gridMeet E s) ≤ q * μ (gridMeet E s)) (m k : ℕ) :
    μ (atLeastGrid E m k) ≤ 2^m * q^k := by
  classical
  let L := ((Finset.range m).powerset).filter fun s => k ≤ s.card
  have he : atLeastGrid E m k = ⋃ s ∈ L, gridMeet E s := by
    ext ω
    simp [L,atLeastGrid,and_assoc]
  rw [he]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ L, q^k := Finset.sum_le_sum (fun s hs =>
      (fixed_grid_subset_bound μ E q hcond s).trans
        (pow_le_pow_of_le_one (zero_le q) hq (Finset.mem_filter.mp hs).2))
    _ = (L.card : ℝ≥0∞)*q^k := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_right'
      have hc := Finset.card_filter_le (s := (Finset.range m).powerset) (p := fun s => k ≤ s.card)
      simp only [Finset.card_powerset,Finset.card_range] at hc
      exact_mod_cast hc

end XuLargeN
