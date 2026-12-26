import NativeFockR69

/-! Actual shifted number form in physical finite Fock coordinates:
completing the square is proved from the unshifted number form and
actual adjacent-sector annihilation pairing, not assumed. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def shiftedColumn {n : ℕ} (L : PhysSpace → ℝ) (u : Sector n → E)
    (v : Sector (n+1) → E) (w : PhysSpace × Sector n) : E :=
  Real.sqrt (n+1) • v (Fin.cons w.1 w.2) + L w.1 • u w.2

def columnEnergy {n : ℕ} (L : PhysSpace → ℝ) (u : Sector n → E) (v : Sector (n+1) → E) : ℝ :=
  ∫ w, ‖shiftedColumn L u v w‖ ^ 2 ∂(volume : Measure PhysSpace).prod (ν n)

theorem shiftedColumn_relation {n : ℕ} (L : PhysSpace → ℝ) (u : Sector n → E)
    (v : Sector (n+1) → E) :
    (shiftedColumn L u v) ∘ slot (0 : Fin (n+1)) =
      fun z => placement L u (0 : Fin (n+1)) z + Real.sqrt (n+1) • v z := by
  funext z
  have hs : Fin.cons (z 0) ((0 : Fin (n+1)).removeNth z) = z := by
    rw [← Fin.insertNth_self_removeNth (0 : Fin (n+1)) z, Fin.insertNth_zero]
    rfl
  simp only [Function.comp_apply, shiftedColumn, placement, slot_fst, slot_snd, hs]
  exact add_comm _ _

theorem shiftedColumn_memLp {n : ℕ} (L : PhysSpace → ℝ) (u : Sector n → E)
    (v : Sector (n+1) → E) (hL : MemLp L 2 volume)
    (hu : MemLp u 2 (ν n)) (hv : MemLp v 2 (ν (n+1))) :
    MemLp (shiftedColumn L u v) 2 ((volume : Measure PhysSpace).prod (ν n)) := by
  have hp := (placement_memLp_norm (0 : Fin (n+1)) L u hL hu).1.add (hv.const_smul (Real.sqrt (n+1)))
  have hp' : MemLp (shiftedColumn L u v ∘ slot (0 : Fin (n+1))) 2 (ν (n+1)) := by
    rw [shiftedColumn_relation]
    exact hp
  have hq := hp'.comp_measurePreserving ((slot_mp (0 : Fin (n+1))).symm _)
  convert hq using 1


theorem physical_column_square {n : ℕ} (L : PhysSpace → ℝ) (u : Sector n → E)
    (v : Sector (n+1) → E) (hL : MemLp L 2 volume)
    (hu : MemLp u 2 (ν n)) (hv : MemLp v 2 (ν (n+1))) (hB : Bosonic v) :
    columnEnergy L u v = (n+1 : ℝ)*sectorEnergy v +
      2*pairEnergy u (annihilate L v) + smearEnergy L * sectorEnergy u := by
  unfold columnEnergy
  rw [← (slot_mp (0 : Fin (n+1))).integral_comp (slot (0 : Fin (n+1))).measurableEmbedding
    (fun w => ‖shiftedColumn L u v w‖ ^ 2)]
  change sectorEnergy (shiftedColumn L u v ∘ slot (0 : Fin (n+1))) = _
  rw [shiftedColumn_relation, energy_add_scaled _ _ _
    (placement_memLp_norm (0 : Fin (n+1)) L u hL hu).1 hv]
  have hd := (placement_memLp_norm (0 : Fin (n+1)) L u hL hu).2
  change sectorEnergy (placement L u (0 : Fin (n+1))) = smearEnergy L * sectorEnergy u at hd
  rw [hd, actual_placement_adjoint (0 : Fin (n+1)) L u v hL hu hv hB]
  have ha : pairEnergy u (annihilate L v) = Real.sqrt (n+1) * pairEnergy u (contraction L v) := by
    unfold pairEnergy annihilate
    simp_rw [real_inner_smul_right, integral_const_mul]
  rw [ha, Real.sq_sqrt (by positivity : (0:ℝ) ≤ n+1)]
  ring

def shiftedNumberActual (K : ℕ) (L : PhysSpace → ℝ) (ψ : ∀ n, Sector n → E) : ℝ :=
  (∑ n ∈ Finset.range K, columnEnergy L (ψ n) (ψ (n+1))) + smearEnergy L * sectorEnergy (ψ K)

def unshiftedNumberActual (K : ℕ) (ψ : ∀ n, Sector n → E) : ℝ :=
  ∑ n ∈ Finset.range K, (n+1 : ℝ) * sectorEnergy (ψ (n+1))

def fieldExpectationActual (K : ℕ) (L : PhysSpace → ℝ) (ψ : ∀ n, Sector n → E) : ℝ :=
  2 * ∑ n ∈ Finset.range K, pairEnergy (ψ n) (annihilate L (ψ (n+1)))

theorem physical_shifted_number_square (K : ℕ) (L : PhysSpace → ℝ)
    (ψ : ∀ n, Sector n → E) (hL : MemLp L 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n))
    (hB : ∀ n ≤ K, Bosonic (ψ n)) :
    shiftedNumberActual K L ψ = unshiftedNumberActual K ψ +
      fieldExpectationActual K L ψ + smearEnergy L * finiteFockEnergy K ψ := by
  unfold shiftedNumberActual unshiftedNumberActual fieldExpectationActual finiteFockEnergy
  have he (n : ℕ) (hn : n ∈ Finset.range K) :
      columnEnergy L (ψ n) (ψ (n+1)) = (n+1 : ℝ)*sectorEnergy (ψ (n+1)) +
        2*pairEnergy (ψ n) (annihilate L (ψ (n+1))) + smearEnergy L * sectorEnergy (ψ n) :=
    physical_column_square L _ _ hL (hψ _ (Nat.le_of_lt (Finset.mem_range.mp hn)))
      (hψ _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) (hB _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_range_succ (fun n => sectorEnergy (ψ n)) K, mul_add]
  ring

end NeutralFrohlichFock
