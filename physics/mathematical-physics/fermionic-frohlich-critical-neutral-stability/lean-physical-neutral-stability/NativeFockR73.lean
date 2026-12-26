import NativeFockR72

/-! Actual finite Fock field B = shifted annihilator + shifted creator,
and its norm estimate in physical sectors including the created terminal
sector; makes the paper's short-field estimate unconditional in CCR. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

def shiftedAnAction (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) (n : ℕ) : Sector n → E :=
  if n < K then fun z => annihilate f (ψ (n+1)) z + c • ψ n z
  else if n = K then fun z => c • ψ n z else 0

def shiftedCrAction (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) : (n : ℕ) → Sector n → E
  | 0 => fun z => c • ψ 0 z
  | n+1 => if n < K then fun z => create f (ψ n) z + c • ψ (n+1) z
            else if n = K then create f (ψ n) else 0

def shiftedFieldAction (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) (n : ℕ) : Sector n → E :=
  fun z => shiftedAnAction K f c ψ n z + shiftedCrAction K f c ψ n z

def fieldEnergyActual (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) : ℝ :=
  ∑ n ∈ Finset.range (K+2), sectorEnergy (shiftedFieldAction K f c ψ n)

theorem action_annihilator_energy (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) :
    (∑ n ∈ Finset.range (K+2), sectorEnergy (shiftedAnAction K f c ψ n)) =
      shiftedAnEnergy K f c ψ := by
  change (∑ n ∈ Finset.range (K+1+1), sectorEnergy (shiftedAnAction K f c ψ n)) = _
  rw [Finset.sum_range_succ _ (K+1), Finset.sum_range_succ _ K]
  have h0 : shiftedAnAction K f c ψ (K+1) = 0 := by
    simp [shiftedAnAction]
  have hk : shiftedAnAction K f c ψ K = fun z => c • ψ K z := by
    simp [shiftedAnAction]
  rw [h0,hk,energy_smul]
  have hz : sectorEnergy (0 : Sector (K+1) → E) = 0 := by simp [sectorEnergy]
  rw [hz, add_zero]
  unfold shiftedAnEnergy
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  simp [shiftedAnAction, Finset.mem_range.mp hn]

theorem action_creator_energy (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) :
    (∑ n ∈ Finset.range (K+2), sectorEnergy (shiftedCrAction K f c ψ n)) =
      shiftedCrEnergy K f c ψ := by
  change (∑ n ∈ Finset.range (K+1+1), sectorEnergy (shiftedCrAction K f c ψ n)) = _
  rw [Finset.sum_range_succ' _ (K+1), Finset.sum_range_succ _ K]
  have h0 : shiftedCrAction K f c ψ 0 = fun z => c • ψ 0 z := rfl
  have hk : shiftedCrAction K f c ψ (K+1) = create f (ψ K) := by
    simp [shiftedCrAction]
  rw [h0, hk, energy_smul]
  unfold shiftedCrEnergy
  have he : (∑ n ∈ Finset.range K, sectorEnergy (shiftedCrAction K f c ψ (n+1))) =
    ∑ n ∈ Finset.range K, sectorEnergy (fun z => create f (ψ n) z + c • ψ (n+1) z) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [shiftedCrAction, Finset.mem_range.mp hn]
  rw [he]
  ring

theorem action_annihilator_memLp (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ) (ψ : ∀ n, Sector n → E)
    (hf : MemLp f 2 volume) (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (n : ℕ) :
    MemLp (shiftedAnAction K f c ψ n) 2 (ν n) := by
  unfold shiftedAnAction
  split_ifs with h h'
  · exact (annihilate_memLp f _ hf (hψ _ (Nat.succ_le_of_lt h))).add
      ((hψ _ h.le).const_smul c)
  · exact (hψ _ h'.le).const_smul c
  · exact MemLp.zero

theorem action_creator_memLp (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ) (ψ : ∀ n, Sector n → E)
    (hf : MemLp f 2 volume) (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (n : ℕ) :
    MemLp (shiftedCrAction K f c ψ n) 2 (ν n) := by
  cases n with
  | zero => exact (hψ _ (Nat.zero_le K)).const_smul c
  | succ n =>
    change MemLp (if n < K then fun z => create f (ψ n) z + c • ψ (n+1) z else if n = K then create f (ψ n) else 0) 2 (ν (n+1))
    split_ifs with h h'
    · exact (create_memLp f _ hf (hψ _ h.le)).add
        ((hψ _ (Nat.succ_le_of_lt h)).const_smul c)
    · exact create_memLp f _ hf (hψ _ h'.le)
    · exact MemLp.zero

theorem actual_fieldEnergy_bound (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) (hf : MemLp f 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) :
    fieldEnergyActual K f c ψ ≤ 2 * shiftedAnEnergy K f c ψ + 2 * shiftedCrEnergy K f c ψ := by
  let A := shiftedAnAction K f c ψ
  let D := shiftedCrAction K f c ψ
  have hb (n : ℕ) :
      sectorEnergy (shiftedFieldAction K f c ψ n) ≤
        2*sectorEnergy (A n) + 2*sectorEnergy (D n) := by
    have ha := action_annihilator_memLp K f c ψ hf hψ n
    have hd := action_creator_memLp K f c ψ hf hψ n
    have h1 := (memLp_two_iff_integrable_sq_norm ha.1).1 ha
    have h2 := (memLp_two_iff_integrable_sq_norm hd.1).1 hd
    have hAD := ha.add hd
    have hs := (memLp_two_iff_integrable_sq_norm hAD.1).1 hAD
    have hp := integral_mono_ae hs ((h1.const_mul 2).add (h2.const_mul 2))
      (Filter.Eventually.of_forall (fun z => field_sum_sq_le (A n z) (D n z)))
    unfold sectorEnergy shiftedFieldAction
    change (∫ z, ‖A n z + D n z‖ ^ 2 ∂ν n) ≤
      (∫ z, 2 * ‖A n z‖ ^ 2 + 2 * ‖D n z‖ ^ 2 ∂ν n) at hp
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul] at hp
    exact hp
  have H := Finset.sum_le_sum (fun n (_ : n ∈ Finset.range (K+2)) => hb n)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  change fieldEnergyActual K f c ψ ≤
    2*(∑ n ∈ Finset.range (K+2), sectorEnergy (shiftedAnAction K f c ψ n)) +
    2*(∑ n ∈ Finset.range (K+2), sectorEnergy (shiftedCrAction K f c ψ n)) at H
  rwa [action_annihilator_energy, action_creator_energy] at H

/-- The actual B-field bound (4.4) at a fixed electronic configuration,
with no assumed field or CCR axiom. The cutoff profiles' supports and
uniform three-component L² trace remain explicit. -/
theorem physical_actual_B_field_gram (K : ℕ) (s : ι → Set PhysSpace)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (h : ι → Fin 3 → PhysSpace → ℝ) (L : PhysSpace → ℝ)
    (ψ : ∀ n, Sector n → E)
    (hzero : ∀ i l y, y ∉ s i → h i l y = 0)
    (hh : ∀ i l, MemLp (h i l) 2 volume) (hL : MemLp L 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (ψ n))
    (C : ℝ) (hC : 0 ≤ C) (htrace : ∀ i, ∑ l, smearEnergy (h i l) ≤ C) :
    (∑ i, ∑ l, fieldEnergyActual K (h i l) (scalarOverlap (h i l) L) ψ) ≤
      4*C*shiftedNumberActual K L ψ + 2*C*(Fintype.card ι : ℝ)*finiteFockEnergy K ψ := by
  calc
    _ ≤ ∑ i, ∑ l, (2 * shiftedAnEnergy K (h i l) (scalarOverlap (h i l) L) ψ +
      2 * shiftedCrEnergy K (h i l) (scalarOverlap (h i l) L) ψ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => actual_fieldEnergy_bound K _ _ ψ (hh i l) hψ
    _ ≤ _ := actual_Fock_shifted_Gram_CCR K s hs hd h L ψ hzero hh hL hψ hB C hC htrace

end NeutralFrohlichFock
