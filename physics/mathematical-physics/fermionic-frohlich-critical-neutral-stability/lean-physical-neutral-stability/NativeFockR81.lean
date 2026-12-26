import NativeFockR80

/-! Actual field expectation as scalar physical phonon-coordinate test.
This forms the bridge from finite Fock field algebra to the previously
checked moving-profile weak derivative. Regularity of the resulting
test in the full electronic form core is still a distinct step. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def sectorFieldDensity {n : ℕ} (u : Sector n → E) (v : Sector (n+1) → E) (y : PhysSpace) : ℝ :=
  ∫ z, inner ℝ (u z) (v (Fin.cons y z)) ∂ν n

theorem sectorField_pair_integrable {n : ℕ} (f : PhysSpace → ℝ)
    (u : Sector n → E) (v : Sector (n+1) → E)
    (hf : MemLp f 2 volume) (hu : MemLp u 2 (ν n)) (hv : MemLp v 2 (ν (n+1))) :
    Integrable (fun w : PhysSpace × Sector n => f w.1 * inner ℝ (u w.2) (v (Fin.cons w.1 w.2)))
      ((volume : Measure PhysSpace).prod (ν n)) := by
  let i : Fin (n+1) := 0
  let e := (slot i).symm
  have hemp := (slot_mp i).symm _
  have hI := integrable_pair (placement f u i) v (placement_memLp_norm i f u hf hu).1 hv
  have hi := (hemp.integrable_comp hI.1).2 hI
  have he : (fun w : PhysSpace × Sector n => f w.1 * inner ℝ (u w.2) (v (Fin.cons w.1 w.2))) =
      (fun z => inner ℝ (placement f u i z) (v z)) ∘ e := by
    funext w
    change _ = inner ℝ (placement f u i (Fin.insertNth i w.1 w.2)) (v (Fin.insertNth i w.1 w.2))
    rw [placement, Fin.insertNth_apply_same, Fin.removeNth_insertNth, real_inner_smul_left]
    unfold i
    rw [Fin.insertNth_zero]
    rfl
  rwa [←he] at hi

/-- The complete adjacent-sector pairing is exactly the integral of a
physical scalar test, with no pointwise field operator distribution. -/
theorem physical_sectorField_pair {n : ℕ} (f : PhysSpace → ℝ)
    (u : Sector n → E) (v : Sector (n+1) → E)
    (hf : MemLp f 2 volume) (hu : MemLp u 2 (ν n)) (hv : MemLp v 2 (ν (n+1))) (hB : Bosonic v) :
    pairEnergy u (annihilate f v) =
      Real.sqrt (n+1) * (∫ y, f y * sectorFieldDensity u v y) := by
  let i : Fin (n+1) := 0
  let e := (slot i).symm
  have hemp := (slot_mp i).symm _
  let F : PhysSpace × Sector n → ℝ := fun w => f w.1 * inner ℝ (u w.2) (v (Fin.cons w.1 w.2))
  have hInt := sectorField_pair_integrable f u v hf hu hv
  have he : F = (fun z => inner ℝ (placement f u i z) (v z)) ∘ e := by
    funext w
    change _ = inner ℝ (placement f u i (Fin.insertNth i w.1 w.2)) (v (Fin.insertNth i w.1 w.2))
    rw [placement, Fin.insertNth_apply_same, Fin.removeNth_insertNth, real_inner_smul_left]
    unfold i
    rw [Fin.insertNth_zero]
    rfl
  have hF : (∫ w, F w ∂(volume : Measure PhysSpace).prod (ν n)) =
      pairEnergy (placement f u i) v := by
    rw [he]
    exact hemp.integral_comp e.measurableEmbedding (fun z => inner ℝ (placement f u i z) (v z))
  have hF' : (∫ w, F w ∂(volume : Measure PhysSpace).prod (ν n)) =
      ∫ y, f y * sectorFieldDensity u v y := by
    rw [integral_prod F hInt]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      change (∫ z, f y * inner ℝ (u z) (v (Fin.cons y z)) ∂ν n) =
        f y * ∫ z, inner ℝ (u z) (v (Fin.cons y z)) ∂ν n
      exact integral_const_mul _ _
  have hc : pairEnergy u (annihilate f v) = Real.sqrt (n+1) * pairEnergy u (contraction f v) := by
    unfold pairEnergy annihilate
    simp_rw [real_inner_smul_right, integral_const_mul]
  rw [hc, ← actual_placement_adjoint i f u v hf hu hv hB, ← hF, hF']

def finiteFieldDensity (K : ℕ) (ψ : ∀ n : ℕ, Sector n → E) (y : PhysSpace) : ℝ :=
  2*∑ n ∈ Finset.range K, Real.sqrt (n+1)*sectorFieldDensity (ψ n) (ψ (n+1)) y

theorem physical_finiteField_density (K : ℕ) (f : PhysSpace → ℝ) (ψ : ∀ n, Sector n → E)
    (hf : MemLp f 2 volume) (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (ψ n)) :
    fieldExpectationActual K f ψ = ∫ y, f y * finiteFieldDensity K ψ y := by
  have hInt (n : ℕ) (hn : n ∈ Finset.range K) :
      Integrable (fun y => f y * sectorFieldDensity (ψ n) (ψ (n+1)) y) volume := by
    have H := sectorField_pair_integrable f (ψ n) (ψ (n+1)) hf
      (hψ _ (Nat.le_of_lt (Finset.mem_range.mp hn))) (hψ _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
    have hHd := H.integral_prod_left
    convert hHd using 1
    funext y
    exact (integral_const_mul _ _).symm
  unfold fieldExpectationActual finiteFieldDensity
  have he (n : ℕ) (hn : n ∈ Finset.range K) :
      pairEnergy (ψ n) (annihilate f (ψ (n+1))) =
        Real.sqrt (n+1)*(∫ y, f y * sectorFieldDensity (ψ n) (ψ (n+1)) y) :=
    physical_sectorField_pair f _ _ hf (hψ _ (Nat.le_of_lt (Finset.mem_range.mp hn)))
      (hψ _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) (hB _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
  rw [Finset.sum_congr rfl he]
  have heI : (fun y => f y * (2 * ∑ n ∈ Finset.range K, Real.sqrt (n+1)*sectorFieldDensity (ψ n) (ψ (n+1)) y)) =
    fun y => 2*∑ n ∈ Finset.range K, Real.sqrt (n+1)*(f y * sectorFieldDensity (ψ n) (ψ (n+1)) y) := by
    funext y
    rw [←mul_assoc, mul_comm (f y) 2, mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [heI, integral_const_mul, integral_finset_sum _ (fun n hn => (hInt n hn).const_mul _)]
  simp_rw [integral_const_mul]

end NeutralFrohlichFock
