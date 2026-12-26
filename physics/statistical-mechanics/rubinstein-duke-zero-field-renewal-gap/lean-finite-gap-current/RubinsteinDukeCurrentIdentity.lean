import RubinsteinDukeActualOccupancyGap

open Finset
open scoped BigOperators
namespace RubinsteinDuke

theorem finite_current_telescope (J : ℕ → ℝ) (i : ℕ) :
    (∑ j ∈ Finset.range i, (J j - J (j+1))) = J 0 - J i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ,ih]; ring

theorem finite_current_truncated_sum (J : ℕ → ℝ) (i L : ℕ) (hi : i ≤ L) :
    (∑ j ∈ Finset.range L, if j < i then J j - J (j+1) else 0) = J 0 - J i := by
  rw [← Finset.sum_filter]
  have he : (Finset.range L).filter (· < i) = Finset.range i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [he,finite_current_telescope]

noncomputable def rdResistance (L : ℕ) (κ : ℝ) (i : ℕ) : ℝ :=
  if i=0 ∨ i=L then 1/κ else 1

noncomputable def rdTotalResistance (L : ℕ) (κ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (L+1), rdResistance L κ i

theorem rdTotalResistance_formula (L : ℕ) (hL : 0 < L) (κ : ℝ) :
    rdTotalResistance L κ = (L:ℝ)-1+2/κ := by
  unfold rdTotalResistance
  rw [Finset.sum_range_succ]
  have hlast : rdResistance L κ L = 1/κ := by simp [rdResistance]
  rw [hlast]
  have he (i : ℕ) (hi : i ∈ Finset.range L) :
      rdResistance L κ i = 1 + (if i=0 then (1/κ)-1 else 0) := by
    have hne : i ≠ L := by have hh := Finset.mem_range.mp hi; omega
    by_cases hzero : i=0 <;> simp [rdResistance,hzero,hne]
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib]
  have hzero : (∑ i ∈ Finset.range L, if i=0 then (1/κ)-1 else 0) = (1/κ)-1 := by
    rw [Finset.sum_eq_single 0,if_pos rfl]
    · intro i _ hi; simp [hi]
    · simp [hL]
  rw [hzero]
  simp
  ring

theorem rdTotalResistance_positive (L : ℕ) (hL : 0 < L) (κ : ℝ) (hκ : 0 < κ) :
    0 < rdTotalResistance L κ := by
  unfold rdTotalResistance
  apply Finset.sum_pos
  · intro i _
    simp only [rdResistance]
    split_ifs <;> positivity
  · exact ⟨0,Finset.mem_range.mpr (by omega)⟩

noncomputable def rdTailResistance (L : ℕ) (κ : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (L+1), if j < i then rdResistance L κ i else 0

noncomputable def rdHeight (L : ℕ) (κ : ℝ) (η : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range L, rdTailResistance L κ j * η j) / rdTotalResistance L κ

noncomputable def rdWeightedCurrent (L : ℕ) (κ : ℝ) (J : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (L+1), rdResistance L κ i * J i) / rdTotalResistance L κ

theorem rd_tail_weight_conservation (L : ℕ) (κ : ℝ) (J : ℕ → ℝ) :
    ∑ j ∈ Finset.range L, rdTailResistance L κ j * (J j - J (j+1)) =
      rdTotalResistance L κ * J 0 -
        ∑ i ∈ Finset.range (L+1), rdResistance L κ i * J i := by
  unfold rdTailResistance rdTotalResistance
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs (i : ℕ) (hi : i ∈ Finset.range (L+1)) :
      (∑ j ∈ Finset.range L, (if j < i then rdResistance L κ i else 0) * (J j - J (j+1))) =
        rdResistance L κ i * (J 0 - J i) := by
    have hbound : i ≤ L := by have hh := Finset.mem_range.mp hi; omega
    simp_rw [ite_mul,zero_mul]
    have ht (j : ℕ) :
        (if j < i then rdResistance L κ i * (J j - J (j+1)) else 0) =
          rdResistance L κ i * (if j < i then J j - J (j+1) else 0) := by
      split_ifs <;> simp
    simp_rw [ht]
    rw [← Finset.mul_sum,finite_current_truncated_sum J i L hbound]
  rw [Finset.sum_congr rfl hs]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

/-- Deterministic identity for any two configurations and any currents satisfying the sitewise
conservation law. The identity is exact before, at, or after killing of a distinguished particle. -/
theorem rd_actual_current_height_identity (L : ℕ) (hL : 0 < L) (κ : ℝ) (hκ : 0 < κ)
    (η₀ η₁ J : ℕ → ℝ)
    (hcon : ∀ j < L, η₁ j - η₀ j = J j - J (j+1)) :
    J 0 = rdWeightedCurrent L κ J + rdHeight L κ η₁ - rdHeight L κ η₀ := by
  have hsum (j : ℕ) (hj : j ∈ Finset.range L) :
      rdTailResistance L κ j * η₁ j - rdTailResistance L κ j * η₀ j =
      rdTailResistance L κ j * (J j - J (j+1)) := by
    rw [← mul_sub,hcon j (Finset.mem_range.mp hj)]
  have h := rd_tail_weight_conservation L κ J
  unfold rdWeightedCurrent rdHeight
  have hn := (rdTotalResistance_positive L hL κ hκ).ne'
  field_simp
  have hsum2 : (∑ j ∈ Finset.range L, rdTailResistance L κ j * η₁ j) - (∑ j ∈ Finset.range L, rdTailResistance L κ j * η₀ j) = rdTotalResistance L κ * J 0 - (∑ i ∈ Finset.range (L+1), rdResistance L κ i * J i) := by
    rw [← Finset.sum_sub_distrib,Finset.sum_congr rfl hsum,h]
  linarith only [hsum2]

def rdInstantaneousDrift (L : ℕ) (κ ρ : ℝ) (η : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i=0 then κ*(ρ-η 0) else if i=L then κ*(η (L-1)-ρ) else η (i-1)-η i

def rdExtendedDensity (L : ℕ) (ρ : ℝ) (η : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i=0 ∨ i=L+1 then ρ else η (i-1)

theorem rd_weighted_drift_difference (L : ℕ) (hL : 0 < L) (κ ρ : ℝ) (hκ : 0 < κ)
    (η : ℕ → ℝ) (i : ℕ) (hi : i ≤ L) :
    rdResistance L κ i * rdInstantaneousDrift L κ ρ η i =
      rdExtendedDensity L ρ η i - rdExtendedDensity L ρ η (i+1) := by
  have hk := hκ.ne'
  by_cases hzero : i=0
  · subst i
    have hne : L ≠ 0 := by omega
    simp [rdResistance,rdInstantaneousDrift,rdExtendedDensity,hne,hk]
  · by_cases hlast : i=L
    · subst i
      simp [rdResistance,rdInstantaneousDrift,rdExtendedDensity,hzero,hk]
    · have hne₁ : i ≠ L+1 := by omega
      have hne₂ : i+1 ≠ L+1 := by omega
      simp [rdResistance,rdInstantaneousDrift,rdExtendedDensity,hzero,hlast,hne₁]

/-- Exact weighted compensator drift cancellation with both reservoirs included. -/
theorem rd_weighted_current_drift_zero (L : ℕ) (hL : 0 < L) (κ ρ : ℝ) (hκ : 0 < κ)
    (η : ℕ → ℝ) :
    ∑ i ∈ Finset.range (L+1), rdResistance L κ i * rdInstantaneousDrift L κ ρ η i = 0 := by
  have hs (i : ℕ) (hi : i ∈ Finset.range (L+1)) :=
    rd_weighted_drift_difference L hL κ ρ hκ η i (by have hh := Finset.mem_range.mp hi; omega)
  rw [Finset.sum_congr rfl hs,finite_current_telescope]
  simp [rdExtendedDensity]

end RubinsteinDuke

#print axioms RubinsteinDuke.rdTotalResistance_formula
#print axioms RubinsteinDuke.rd_actual_current_height_identity
#print axioms RubinsteinDuke.rd_weighted_current_drift_zero
