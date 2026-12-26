import NativeFockR71

/-! The N-uniform short-field Gram estimate of the neutral Fröhlich
paper, derived on physical finite Fock coordinates. The actual
shifted CCR vacuum cost is included. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

def scalarOverlap (f L : PhysSpace → ℝ) : ℝ := ∫ y, f y * L y

theorem actual_column_disjoint (n : ℕ) (s : ι → Set PhysSpace)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (h : ι → Fin 3 → PhysSpace → ℝ) (L : PhysSpace → ℝ)
    (u : Sector n → E) (v : Sector (n+1) → E)
    (hzero : ∀ i l y, y ∉ s i → h i l y = 0)
    (hh : ∀ i l, MemLp (h i l) 2 volume) (hL : MemLp L 2 volume)
    (hu : MemLp u 2 (ν n)) (hv : MemLp v 2 (ν (n+1)))
    (C : ℝ) (hC : 0 ≤ C)
    (htrace : ∀ i, ∑ l, smearEnergy (h i l) ≤ C) :
    (∑ i, ∑ l, sectorEnergy (fun z => annihilate (h i l) v z + scalarOverlap (h i l) L • u z)) ≤
      C * columnEnergy L u v := by
  let μ : Measure PhysSpace := volume
  let g : Sector n × PhysSpace → E := fun w => shiftedColumn L u v w.swap
  have hsw : MeasurePreserving (Prod.swap : Sector n × PhysSpace → PhysSpace × Sector n)
      ((ν n).prod μ) (μ.prod (ν n)) := Measure.measurePreserving_swap
  have hg : MemLp g 2 ((ν n).prod μ) :=
    (shiftedColumn_memLp L u v hL hu hv).comp_measurePreserving hsw
  have hGram := physical_product_disjoint_gram μ (ν n) s hs hd h g hzero hh hg C hC htrace
  have he (i : ι) (l : Fin 3) :
      (∫ z, ‖sliceSmear μ (h i l) g z‖ ^ 2 ∂ν n) =
        sectorEnergy (fun z => annihilate (h i l) v z + scalarOverlap (h i l) L • u z) := by
    apply integral_congr_ae
    filter_upwards [actual_shifted_smear (h i l) L u v (hh i l) hL hu hv] with z hz
    change ‖sliceSmear μ (h i l) g z‖ ^ 2 =
      ‖annihilate (h i l) v z + scalarOverlap (h i l) L • u z‖ ^ 2
    rw [hz]
    rfl
  simp_rw [he] at hGram
  have hG : (∫ w, ‖g w‖ ^ 2 ∂(ν n).prod μ) = columnEnergy L u v := by
    unfold columnEnergy
    exact hsw.integral_comp (MeasurableEquiv.prodComm : Sector n × PhysSpace ≃ᵐ PhysSpace × Sector n).measurableEmbedding
      (fun w => ‖shiftedColumn L u v w‖ ^ 2)
  rw [hG] at hGram
  exact hGram

/-- Actual annihilation-column disjoint Gram after summing every Fock
sector; no truncation loss at the top shifted sector. -/
theorem actual_Fock_annihilator_gram (K : ℕ) (s : ι → Set PhysSpace)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (h : ι → Fin 3 → PhysSpace → ℝ) (L : PhysSpace → ℝ)
    (ψ : ∀ n, Sector n → E)
    (hzero : ∀ i l y, y ∉ s i → h i l y = 0)
    (hh : ∀ i l, MemLp (h i l) 2 volume) (hL : MemLp L 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n))
    (C : ℝ) (hC : 0 ≤ C) (htrace : ∀ i, ∑ l, smearEnergy (h i l) ≤ C) :
    (∑ i, ∑ l, shiftedAnEnergy K (h i l) (scalarOverlap (h i l) L) ψ) ≤
      C * shiftedNumberActual K L ψ := by
  let A : ι → Fin 3 → ℕ → ℝ := fun i l n =>
    sectorEnergy (fun z => annihilate (h i l) (ψ (n+1)) z + scalarOverlap (h i l) L • ψ n z)
  let T : ι → Fin 3 → ℝ := fun i l => (scalarOverlap (h i l) L)^2 * sectorEnergy (ψ K)
  have hb (n : ℕ) (hn : n ∈ Finset.range K) :
      (∑ i, ∑ l, A i l n) ≤ C * columnEnergy L (ψ n) (ψ (n+1)) :=
    actual_column_disjoint n s hs hd h L _ _ hzero hh hL
      (hψ _ (Nat.le_of_lt (Finset.mem_range.mp hn)))
      (hψ _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) C hC htrace
  have htop := actual_column_disjoint K s hs hd h L (ψ K) (fun _ => (0 : E)) hzero hh hL
    (hψ K le_rfl) (MemLp.zero) C hC htrace
  have ha0 (i : ι) (l : Fin 3) :
      annihilate (h i l) (fun _ : Sector (K+1) => (0 : E)) = 0 := by
    funext z
    simp [annihilate, contraction]
  have htopC : columnEnergy L (ψ K) (fun _ : Sector (K+1) => (0 : E)) =
      smearEnergy L * sectorEnergy (ψ K) := by
    have h0 : Bosonic (fun _ : Sector (K+1) => (0 : E)) := by intro e z; rfl
    change columnEnergy L (ψ K) (0 : Sector (K+1) → E) = _
    rw [physical_column_square L (ψ K) _ hL (hψ _ le_rfl) MemLp.zero h0]
    simp [sectorEnergy, pairEnergy, annihilate, contraction]
  rw [htopC] at htop
  simp_rw [ha0, Pi.zero_apply, zero_add, energy_smul] at htop
  have htop' : (∑ i, ∑ l, T i l) ≤ C * (smearEnergy L * sectorEnergy (ψ K)) := htop
  have hsum : (∑ n ∈ Finset.range K, ∑ i, ∑ l, A i l n) ≤
      C * (∑ n ∈ Finset.range K, columnEnergy L (ψ n) (ψ (n+1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hb
  have he : (∑ i, ∑ l, shiftedAnEnergy K (h i l) (scalarOverlap (h i l) L) ψ) =
      (∑ n ∈ Finset.range K, ∑ i, ∑ l, A i l n) + ∑ i, ∑ l, T i l := by
    change (∑ i, ∑ l, ((∑ n ∈ Finset.range K, A i l n) + T i l)) = _
    simp only [Finset.sum_add_distrib]
    congr 1
    calc
      _ = ∑ i, ∑ n ∈ Finset.range K, ∑ l, A i l n := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [he]
  unfold shiftedNumberActual
  linarith

/-- Physical Gram estimate including the actual shifted creator norm
(the vacuum-trace contribution). This is the paper's N-uniform
estimate before insertion into electronic integration by parts. -/
theorem actual_Fock_shifted_Gram_CCR (K : ℕ) (s : ι → Set PhysSpace)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (h : ι → Fin 3 → PhysSpace → ℝ) (L : PhysSpace → ℝ)
    (ψ : ∀ n, Sector n → E)
    (hzero : ∀ i l y, y ∉ s i → h i l y = 0)
    (hh : ∀ i l, MemLp (h i l) 2 volume) (hL : MemLp L 2 volume)
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (ψ n))
    (C : ℝ) (hC : 0 ≤ C) (htrace : ∀ i, ∑ l, smearEnergy (h i l) ≤ C) :
    (∑ i, ∑ l, (2 * shiftedAnEnergy K (h i l) (scalarOverlap (h i l) L) ψ +
                2 * shiftedCrEnergy K (h i l) (scalarOverlap (h i l) L) ψ)) ≤
      4*C*shiftedNumberActual K L ψ + 2*C*(Fintype.card ι : ℝ)*finiteFockEnergy K ψ := by
  have hAn := actual_Fock_annihilator_gram K s hs hd h L ψ hzero hh hL hψ C hC htrace
  have hV : (∑ i, ∑ l, smearEnergy (h i l)) ≤ C * (Fintype.card ι : ℝ) := by
    calc
      _ ≤ ∑ i : ι, C := Finset.sum_le_sum fun i _ => htrace i
      _ = _ := by simp [mul_comm]
  have hp : 0 ≤ finiteFockEnergy K ψ := by
    unfold finiteFockEnergy sectorEnergy
    exact Finset.sum_nonneg fun n _ => integral_nonneg fun z => sq_nonneg _
  simp_rw [physical_shifted_Fock_CCR K _ _ ψ (hh _ _) hψ hB]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 := mul_le_mul_of_nonneg_left hAn (show (0 : ℝ) ≤ 4 by norm_num)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (show (0 : ℝ) ≤ 2 by norm_num)) hp
  linarith

end NeutralFrohlichFock
