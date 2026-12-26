import NativeFockR74

/-! A physical residual-field expectation estimate. In contrast with
the operator norm estimate, this uses only shifted annihilation and
does not introduce a vacuum trace term. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem physical_pair_abs_le {n : ℕ} (u v : Sector n → E)
    (hu : MemLp u 2 (ν n)) (hv : MemLp v 2 (ν n)) :
    |pairEnergy u v| ≤ Real.sqrt (sectorEnergy u) * Real.sqrt (sectorEnergy v) := by
  have hholder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hu' : MemLp (fun z => ‖u z‖) (ENNReal.ofReal (2 : ℝ)) (ν n) := by simpa using hu.norm
  have hv' : MemLp (fun z => ‖v z‖) (ENNReal.ofReal (2 : ℝ)) (ν n) := by simpa using hv.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hholder
    (Filter.Eventually.of_forall fun z => norm_nonneg (u z))
    (Filter.Eventually.of_forall fun z => norm_nonneg (v z)) hu' hv'
  have ht : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x => Real.rpow_natCast x 2
  have hcs' : (∫ z, ‖u z‖ * ‖v z‖ ∂ν n) ≤ Real.sqrt (sectorEnergy u) * Real.sqrt (sectorEnergy v) := by
    unfold sectorEnergy
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    simpa only [ht] using hcs
  have hnorm : ‖pairEnergy u v‖ ≤ ∫ z, ‖inner ℝ (u z) (v z)‖ ∂ν n :=
    norm_integral_le_integral_norm _
  have hbound := integral_mono_ae (integrable_pair _ _ hu hv).norm (hu.norm.integrable_mul hv.norm)
    (Filter.Eventually.of_forall fun z => norm_inner_le_norm (u z) (v z))
  exact (Real.norm_eq_abs _ ▸ hnorm).trans (hbound.trans hcs')

theorem finite_pair_abs_le (K : ℕ) (u v : ∀ n, Sector n → E)
    (hu : ∀ n ≤ K, MemLp (u n) 2 (ν n)) (hv : ∀ n ≤ K, MemLp (v n) 2 (ν n)) :
    |∑ n ∈ Finset.range (K+1), pairEnergy (u n) (v n)| ≤
      Real.sqrt (finiteFockEnergy K u) * Real.sqrt (finiteFockEnergy K v) := by
  have hpos (w : ∀ n, Sector n → E) (n : ℕ) : 0 ≤ sectorEnergy (w n) :=
    integral_nonneg fun z => sq_nonneg _
  unfold finiteFockEnergy
  calc
    _ ≤ ∑ n ∈ Finset.range (K+1), |pairEnergy (u n) (v n)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (K+1), Real.sqrt (sectorEnergy (u n)) * Real.sqrt (sectorEnergy (v n)) :=
      Finset.sum_le_sum fun n hn => physical_pair_abs_le _ _
        (hu _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hv _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (hpos u) (hpos v)

theorem actual_shiftedAn_energy_short (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) :
    finiteFockEnergy K (shiftedAnAction K f c ψ) = shiftedAnEnergy K f c ψ := by
  have H := action_annihilator_energy K f c ψ
  change (∑ n ∈ Finset.range (K+1+1), sectorEnergy (shiftedAnAction K f c ψ n)) = _ at H
  rw [Finset.sum_range_succ _ (K+1)] at H
  have h0 : shiftedAnAction K f c ψ (K+1) = 0 := by simp [shiftedAnAction]
  rw [h0] at H
  simpa [finiteFockEnergy, sectorEnergy] using H

theorem actual_shiftedAn_zero (K : ℕ) (ψ : ∀ n, Sector n → E) :
    shiftedAnEnergy K 0 0 ψ = 0 := by
  simp [shiftedAnEnergy, annihilate, contraction, sectorEnergy]

/-- Single smearing contraction norm estimate with actual shifted
number form. It is the singleton case of the exact physical Gram. -/
theorem physical_single_shifted_ann_bound (K : ℕ) (f L : PhysSpace → ℝ)
    (ψ : ∀ n, Sector n → E) (hf : MemLp f 2 volume) (hL : MemLp L 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) :
    shiftedAnEnergy K f (scalarOverlap f L) ψ ≤ smearEnergy f * shiftedNumberActual K L ψ := by
  let s : Unit → Set PhysSpace := fun _ => univ
  let h : Unit → Fin 3 → PhysSpace → ℝ := fun _ l => if l=0 then f else 0
  have hh (i : Unit) (l : Fin 3) : MemLp (h i l) 2 volume := by
    by_cases hl : l=0 <;> simp [h, hl, hf, MemLp.zero]
  have htrace (i : Unit) : ∑ l, smearEnergy (h i l) ≤ smearEnergy f := by
    simp [h, Fin.sum_univ_succ, smearEnergy]
  have hC : 0 ≤ smearEnergy f := integral_nonneg fun y => sq_nonneg _
  have H := actual_Fock_annihilator_gram K s (fun _ => MeasurableSet.univ)
    (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
    h L ψ (by intro i l y hy; exact (hy (mem_univ y)).elim) hh hL hψ _ hC htrace
  have hz : scalarOverlap 0 L = 0 := by simp [scalarOverlap]
  simpa [h, Fintype.sum_unique, Fin.sum_univ_succ, hz, actual_shiftedAn_zero] using H

/-- Actual residual-field pairing bound with no vacuum trace term. -/
theorem physical_residual_field_expectation_bound (K : ℕ) (f L : PhysSpace → ℝ)
    (ψ : ∀ n, Sector n → E) (hf : MemLp f 2 volume) (hL : MemLp L 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (ψ n)) :
    |physical_field_pair K f (scalarOverlap f L) ψ| ≤
      2 * Real.sqrt (finiteFockEnergy K ψ) *
        Real.sqrt (smearEnergy f * shiftedNumberActual K L ψ) := by
  let c := scalarOverlap f L
  have hpair := finite_pair_abs_le K ψ (shiftedAnAction K f c ψ) hψ
    (fun n _ => action_annihilator_memLp K f c ψ hf hψ n)
  rw [actual_shiftedAn_energy_short] at hpair
  have he := actual_shifted_annihilation_pair K f c ψ hf hψ
  have hf' := physical_field_expectation_square K f c ψ hf hψ hB
  unfold fieldExpectationActual at hf'
  have hsame : physical_field_pair K f c ψ =
      2 * ∑ n ∈ Finset.range (K+1), pairEnergy (ψ n) (shiftedAnAction K f c ψ n) := by
    rw [he, hf']
    ring
  have hmono := Real.sqrt_le_sqrt (physical_single_shifted_ann_bound K f L ψ hf hL hψ)
  rw [hsame, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (Real.sqrt (finiteFockEnergy K ψ) * Real.sqrt (shiftedAnEnergy K f c ψ)) :=
      mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)

end NeutralFrohlichFock
