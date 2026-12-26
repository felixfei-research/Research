import NativeFockR68

/-! Exact shifted creation-minus-annihilation squared norm on genuine
finite phonon configurations, preserving the vacuum and terminal sectors. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def finiteFockEnergy (K : ℕ) (ψ : ∀ n : ℕ, Sector n → E) : ℝ :=
  ∑ n ∈ Finset.range (K+1), sectorEnergy (ψ n)

def shiftedAnEnergy (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n : ℕ, Sector n → E) : ℝ :=
  (∑ n ∈ Finset.range K, sectorEnergy (fun z => annihilate f (ψ (n+1)) z + c • ψ n z)) +
    c^2 * sectorEnergy (ψ K)

def shiftedCrEnergy (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n : ℕ, Sector n → E) : ℝ :=
  c^2 * sectorEnergy (ψ 0) +
    (∑ n ∈ Finset.range K, sectorEnergy (fun z => create f (ψ n) z + c • ψ (n+1) z)) +
      sectorEnergy (create f (ψ K))

theorem pairEnergy_comm {n : ℕ} (u v : Sector n → E) :
    pairEnergy u v = pairEnergy v u := by
  simp only [pairEnergy]
  simp_rw [real_inner_comm (u _) (v _)]

/-- For any real shift c, in particular c = √α ∫f L, the physical
shifted operators have exactly the original (unshifted) CCR norm difference. -/
theorem physical_shifted_Fock_CCR (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n : ℕ, Sector n → E) (hf : MemLp f 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n))
    (hB : ∀ n ≤ K, Bosonic (ψ n)) :
    shiftedCrEnergy K f c ψ = shiftedAnEnergy K f c ψ + smearEnergy f * finiteFockEnergy K ψ := by
  have heA (n : ℕ) (hn : n ∈ Finset.range K) :
      sectorEnergy (fun z => annihilate f (ψ (n+1)) z + c • ψ n z) =
      sectorEnergy (annihilate f (ψ (n+1))) + 2*c*pairEnergy (ψ n) (annihilate f (ψ (n+1))) +
        c^2 * sectorEnergy (ψ n) := by
    rw [energy_add_scaled _ _ _ (annihilate_memLp f _ hf (hψ _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))))
      (hψ _ (Nat.le_of_lt (Finset.mem_range.mp hn)))]
    rw [pairEnergy_comm (annihilate f (ψ (n+1))) (ψ n)]
  have heC (n : ℕ) (hn : n ∈ Finset.range K) :
      sectorEnergy (fun z => create f (ψ n) z + c • ψ (n+1) z) =
      sectorEnergy (create f (ψ n)) + 2*c*pairEnergy (ψ n) (annihilate f (ψ (n+1))) +
        c^2 * sectorEnergy (ψ (n+1)) := by
    have h0 := hψ n (Nat.le_of_lt (Finset.mem_range.mp hn))
    have h1 := hψ (n+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
    rw [energy_add_scaled _ _ _ (create_memLp f _ hf h0) h1]
    rw [physical_sector_adjoint f _ _ hf h0 h1 (hB _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))]
  unfold shiftedCrEnergy shiftedAnEnergy finiteFockEnergy
  rw [Finset.sum_congr rfl heC, Finset.sum_congr rfl heA]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp := physical_finite_Fock_CCR K f ψ hf hψ hB
  have hC : (∑ n ∈ Finset.range K, sectorEnergy (create f (ψ n))) + sectorEnergy (create f (ψ K)) =
      smearEnergy f * (∑ n ∈ Finset.range (K+1), sectorEnergy (ψ n)) +
        ∑ n ∈ Finset.range K, sectorEnergy (annihilate f (ψ (n+1))) := by
    rw [← Finset.sum_range_succ]
    exact hp
  have hnorm :
      (∑ n ∈ Finset.range K, sectorEnergy (ψ (n+1))) + sectorEnergy (ψ 0) =
      (∑ n ∈ Finset.range K, sectorEnergy (ψ n)) + sectorEnergy (ψ K) := by
    exact (Finset.sum_range_succ' (fun n => sectorEnergy (ψ n)) K).symm.trans
      (Finset.sum_range_succ (fun n => sectorEnergy (ψ n)) K)
  linarith [congrArg (fun x : ℝ => c^2*x) hnorm]

end NeutralFrohlichFock
