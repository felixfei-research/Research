import NativeFockR73

/-! Actual finite Fock expectation of the shifted field: creator and
annihilator terms are adjoints and combine to twice the latter.
Every pair is an ordinary real Hilbert inner-product integral. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem pair_add_scaled {n : ℕ} (p u v : Sector n → E) (c : ℝ)
    (hp : MemLp p 2 (ν n)) (hu : MemLp u 2 (ν n)) (hv : MemLp v 2 (ν n)) :
    pairEnergy p (fun z => u z + c • v z) = pairEnergy p u + c * pairEnergy p v := by
  unfold pairEnergy
  simp_rw [inner_add_right, real_inner_smul_right]
  rw [integral_add (integrable_pair _ _ hp hu) ((integrable_pair _ _ hp hv).const_mul c), integral_const_mul]

theorem pair_add {n : ℕ} (p u v : Sector n → E)
    (hp : MemLp p 2 (ν n)) (hu : MemLp u 2 (ν n)) (hv : MemLp v 2 (ν n)) :
    pairEnergy p (fun z => u z + v z) = pairEnergy p u + pairEnergy p v := by
  simpa using pair_add_scaled p u v 1 hp hu hv

theorem pair_self_scaled {n : ℕ} (u : Sector n → E) (c : ℝ) :
    pairEnergy u (fun z => c • u z) = c * sectorEnergy u := by
  simp only [pairEnergy, sectorEnergy, real_inner_smul_right, real_inner_self_eq_norm_sq, integral_const_mul]

def physical_field_pair (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) : ℝ :=
  ∑ n ∈ Finset.range (K+1), pairEnergy (ψ n) (shiftedFieldAction K f c ψ n)

theorem actual_shifted_annihilation_pair (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) (hf : MemLp f 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) :
    (∑ n ∈ Finset.range (K+1), pairEnergy (ψ n) (shiftedAnAction K f c ψ n)) =
      (∑ n ∈ Finset.range K, pairEnergy (ψ n) (annihilate f (ψ (n+1)))) + c*finiteFockEnergy K ψ := by
  rw [Finset.sum_range_succ _ K]
  have hk : shiftedAnAction K f c ψ K = fun z => c • ψ K z := by simp [shiftedAnAction]
  rw [hk, pair_self_scaled]
  have he (n : ℕ) (hn : n ∈ Finset.range K) :
      pairEnergy (ψ n) (shiftedAnAction K f c ψ n) =
        pairEnergy (ψ n) (annihilate f (ψ (n+1))) + c * sectorEnergy (ψ n) := by
    have H := Finset.mem_range.mp hn
    simp only [shiftedAnAction, if_pos H]
    rw [pair_add_scaled _ _ _ _ (hψ _ H.le) (annihilate_memLp f _ hf (hψ _ (Nat.succ_le_of_lt H))) (hψ _ H.le)]
    simp [pairEnergy, sectorEnergy, real_inner_self_eq_norm_sq]
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ←Finset.mul_sum]
  unfold finiteFockEnergy
  rw [Finset.sum_range_succ _ K, mul_add]
  ring

theorem actual_shifted_creation_pair (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) (hf : MemLp f 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (ψ n)) :
    (∑ n ∈ Finset.range (K+1), pairEnergy (ψ n) (shiftedCrAction K f c ψ n)) =
      (∑ n ∈ Finset.range K, pairEnergy (ψ n) (annihilate f (ψ (n+1)))) + c*finiteFockEnergy K ψ := by
  rw [Finset.sum_range_succ' _ K]
  change (∑ n ∈ Finset.range K, pairEnergy (ψ (n+1)) (shiftedCrAction K f c ψ (n+1))) +
    pairEnergy (ψ 0) (fun z => c • ψ 0 z) = _
  rw [pair_self_scaled]
  have he (n : ℕ) (hn : n ∈ Finset.range K) :
      pairEnergy (ψ (n+1)) (shiftedCrAction K f c ψ (n+1)) =
        pairEnergy (ψ n) (annihilate f (ψ (n+1))) + c * sectorEnergy (ψ (n+1)) := by
    have H := Finset.mem_range.mp hn
    have h0 := hψ n H.le
    have h1 := hψ (n+1) (Nat.succ_le_of_lt H)
    simp only [shiftedCrAction, if_pos H]
    rw [pair_add_scaled _ _ _ _ h1 (create_memLp f _ hf h0) h1,
      pairEnergy_comm (ψ (n+1)) (create f (ψ n)),
      physical_sector_adjoint f _ _ hf h0 h1 (hB _ (Nat.succ_le_of_lt H))]
    simp [pairEnergy, sectorEnergy, real_inner_self_eq_norm_sq]
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold finiteFockEnergy
  rw [Finset.sum_range_succ' (fun n => sectorEnergy (ψ n)) K, mul_add]
  ring

/-- Exact expectation shift for any physical real smearing f. -/
theorem physical_field_expectation_square (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) (hf : MemLp f 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (ψ n)) :
    physical_field_pair K f c ψ = fieldExpectationActual K f ψ + 2*c*finiteFockEnergy K ψ := by
  unfold physical_field_pair fieldExpectationActual
  have he (n : ℕ) (hn : n ∈ Finset.range (K+1)) :
      pairEnergy (ψ n) (shiftedFieldAction K f c ψ n) =
        pairEnergy (ψ n) (shiftedAnAction K f c ψ n) + pairEnergy (ψ n) (shiftedCrAction K f c ψ n) := by
    exact pair_add _ _ _ (hψ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
      (action_annihilator_memLp K f c ψ hf hψ n) (action_creator_memLp K f c ψ hf hψ n)
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib,
    actual_shifted_annihilation_pair K f c ψ hf hψ,
    actual_shifted_creation_pair K f c ψ hf hψ hB]
  ring

end NeutralFrohlichFock
