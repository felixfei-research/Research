import NativeFockR66

/-! Actual canonical bosonic creation/annihilation norm law, including
the finite-sector endpoint. The commutator is derived from physical
Lebesgue coordinates, symmetry, and Fubini. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def annihilate {n : ℕ} (f : PhysSpace → ℝ) (ψ : Sector (n+1) → E) :
    Sector n → E := fun z => Real.sqrt (n+1) • contraction f ψ z
def create {n : ℕ} (f : PhysSpace → ℝ) (ψ : Sector n → E) :
    Sector (n+1) → E := fun z => (Real.sqrt (n+1))⁻¹ • ∑ i, placement f ψ i z

def sectorEnergy {n : ℕ} (ψ : Sector n → E) : ℝ := ∫ z, ‖ψ z‖ ^ 2 ∂ν n
def smearEnergy (f : PhysSpace → ℝ) : ℝ := ∫ x, ‖f x‖ ^ 2

theorem annihilate_memLp {n : ℕ} (f : PhysSpace → ℝ) (ψ : Sector (n+1) → E)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 (ν (n+1))) :
    MemLp (annihilate f ψ) 2 (ν n) :=
  (contraction_memLp_norm f ψ hf hψ).1.const_smul _

theorem create_memLp {n : ℕ} (f : PhysSpace → ℝ) (ψ : Sector n → E)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 (ν n)) :
    MemLp (create f ψ) 2 (ν (n+1)) := by
  apply MemLp.const_smul
  exact memLp_finset_sum _ (fun i _ => (placement_memLp_norm i f ψ hf hψ).1)

theorem energy_smul {n : ℕ} (c : ℝ) (ψ : Sector n → E) :
    sectorEnergy (fun z => c • ψ z) = c ^ 2 * sectorEnergy ψ := by
  simp only [sectorEnergy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]

theorem energy_sum {n : ℕ} {ι : Type*} [Fintype ι] (u : ι → Sector n → E)
    (hu : ∀ i, MemLp (u i) 2 (ν n)) :
    sectorEnergy (fun z => ∑ i, u i z) =
      ∑ i, ∑ j, ∫ z, inner ℝ (u i z) (u j z) ∂ν n := by
  unfold sectorEnergy
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => integrable_pair _ _ (hu i) (hu j))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finset_sum _ fun j _ => integrable_pair _ _ (hu i) (hu j)

/-- Exact CCR norm identity at every positive particle number. -/
theorem physical_sector_CCR {n : ℕ} (f : PhysSpace → ℝ) (ψ : Sector (n+1) → E)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 (ν (n+1))) (hB : Bosonic ψ) :
    sectorEnergy (create f ψ) =
      smearEnergy f * sectorEnergy ψ + sectorEnergy (annihilate f ψ) := by
  let F := smearEnergy f * sectorEnergy ψ
  let A := sectorEnergy (contraction f ψ)
  have hdiag (i : Fin (n+2)) :
      (∫ w, inner ℝ (placement f ψ i w) (placement f ψ i w) ∂ν (n+2)) = F := by
    simp_rw [real_inner_self_eq_norm_sq]
    exact (placement_memLp_norm i f ψ hf hψ).2
  have hcross (i j : Fin (n+2)) (hij : i ≠ j) :
      (∫ w, inner ℝ (placement f ψ i w) (placement f ψ j w) ∂ν (n+2)) = A :=
    cross_placement_integral f ψ hf hψ hB i j hij
  have hsum (i : Fin (n+2)) :
      (∑ j : Fin (n+2), ∫ w, inner ℝ (placement f ψ i w) (placement f ψ j w) ∂ν (n+2)) =
        F + (n+1 : ℝ) * A := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag]
    rw [Finset.sum_congr rfl (g := fun _ => A) (fun j hj => hcross i j (Finset.ne_of_mem_erase hj).symm)]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [show (n + 2 - 1) = n + 1 by omega]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  unfold create annihilate
  rw [energy_smul, energy_smul, energy_sum _ fun i => (placement_memLp_norm i f ψ hf hψ).1]
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow]
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  have hm : (0 : ℝ) ≤ n + 1 + 1 := by positivity
  push_cast
  rw [Real.sq_sqrt hn, Real.sq_sqrt hm]
  have hmne : (↑n + 1 + 1 : ℝ) ≠ 0 := by positivity
  change (↑n + 1 + 1 : ℝ)⁻¹ * ((↑n + 1 + 1) * (F + (↑n + 1) * A)) = F + (↑n + 1) * A
  field_simp

theorem physical_vacuum_CCR (f : PhysSpace → ℝ) (ψ : Sector 0 → E)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 (ν 0)) :
    sectorEnergy (create f ψ) = smearEnergy f * sectorEnergy ψ := by
  unfold create
  rw [energy_smul]
  norm_num
  change sectorEnergy (fun z : Sector 1 => ∑ i : Fin 1, placement f ψ i z) = _
  have he : (fun z : Sector 1 => ∑ i : Fin 1, placement f ψ i z) = placement f ψ (0 : Fin 1) := by
    funext z
    exact Fin.sum_univ_one _
  rw [he]
  exact (placement_memLp_norm (0 : Fin 1) f ψ hf hψ).2

/-- The finite-Fock-vector norm identity, with the top created sector
retained exactly and the vacuum annihilated to zero. No top-sector
truncation of the CCR occurs. -/
theorem physical_finite_Fock_CCR (K : ℕ) (f : PhysSpace → ℝ)
    (ψ : ∀ n : ℕ, Sector n → E) (hf : MemLp f 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n))
    (hB : ∀ n ≤ K, Bosonic (ψ n)) :
    (∑ n ∈ Finset.range (K+1), sectorEnergy (create f (ψ n))) =
      smearEnergy f * (∑ n ∈ Finset.range (K+1), sectorEnergy (ψ n)) +
        ∑ n ∈ Finset.range K, sectorEnergy (annihilate f (ψ (n+1))) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  rw [physical_vacuum_CCR f (ψ 0) hf (hψ 0 (Nat.zero_le _)), mul_add]
  have hs : (∑ n ∈ Finset.range K, sectorEnergy (create f (ψ (n+1)))) =
      ∑ n ∈ Finset.range K, (smearEnergy f * sectorEnergy (ψ (n+1)) +
        sectorEnergy (annihilate f (ψ (n+1)))) := by
    apply Finset.sum_congr rfl
    intro n hn
    exact physical_sector_CCR f (ψ (n+1)) hf
      (hψ _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
      (hB _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
  rw [hs, Finset.sum_add_distrib, Finset.mul_sum]
  ring

end NeutralFrohlichFock
