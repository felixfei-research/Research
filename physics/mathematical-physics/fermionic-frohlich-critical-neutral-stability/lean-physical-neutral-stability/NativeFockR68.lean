import NativeFockR67

/-! Actual creation/annihilation adjointness and shifted CCR. No
postulated field algebra or renormalized truncation. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def pairEnergy {n : ℕ} (u v : Sector n → E) : ℝ := ∫ z, inner ℝ (u z) (v z) ∂ν n

/-- Physical creation placement is adjoint to one-coordinate
contraction when the test wavefunction has ordinary bosonic symmetry. -/
theorem actual_placement_adjoint {n : ℕ} (i : Fin (n+1)) (f : PhysSpace → ℝ)
    (ψ : Sector n → E) (χ : Sector (n+1) → E)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 (ν n)) (hχ : MemLp χ 2 (ν (n+1)))
    (hB : Bosonic χ) :
    pairEnergy (placement f ψ i) χ = pairEnergy ψ (contraction f χ) := by
  let μ : Measure PhysSpace := volume
  let e := (MeasurableEquiv.prodComm : Sector n × PhysSpace ≃ᵐ PhysSpace × Sector n).trans (slot i).symm
  have hemp : MeasurePreserving e ((ν n).prod μ) (ν (n+1)) :=
    ((slot_mp i).symm _).comp Measure.measurePreserving_swap
  let I : Sector (n+1) → ℝ := fun w => inner ℝ (placement f ψ i w) (χ w)
  let P : Sector n × PhysSpace → ℝ := fun w => inner ℝ (ψ w.1) (f w.2 • χ (Fin.cons w.2 w.1))
  have hPI : P = I ∘ e := by
    funext w
    change inner ℝ (ψ w.1) (f w.2 • χ (Fin.cons w.2 w.1)) =
      inner ℝ (placement f ψ i (Fin.insertNth i w.2 w.1)) (χ (Fin.insertNth i w.2 w.1))
    rw [placement, Fin.insertNth_apply_same, Fin.removeNth_insertNth, bosonic_insert _ hB]
    rw [real_inner_smul_left, real_inner_smul_right]
  have hI : Integrable I (ν (n+1)) :=
    integrable_pair _ _ (placement_memLp_norm i f ψ hf hψ).1 hχ
  have hP : Integrable P ((ν n).prod μ) := by
    rw [hPI]
    exact (hemp.integrable_comp hI.1).2 hI
  let Ξ : Sector n × PhysSpace → E := fun w => χ (Fin.cons w.2 w.1)
  have hΞ : Ξ = χ ∘ e := by
    funext w
    change χ (Fin.cons w.2 w.1) = χ (Fin.insertNth i w.2 w.1)
    exact (bosonic_insert _ hB _ _ _).symm
  have hΞ2 : MemLp Ξ 2 ((ν n).prod μ) := by
    rw [hΞ]
    exact hχ.comp_measurePreserving hemp
  have hg : ∀ᵐ z ∂ν n, Integrable (fun x => f x • Ξ (z,x)) μ := by
    filter_upwards [(memLp_two_iff_integrable_sq_norm hΞ2.1).1 hΞ2 |>.prod_right_ae,
      hΞ2.1.prodMk_left] with z hz hm
    have H := (memLp_two_iff_integrable_sq_norm hm).2 hz
    exact (hf.norm.integrable_mul H.norm).mono' (hf.1.smul H.1)
      (Filter.Eventually.of_forall fun _ => by simp only [norm_smul]; rfl)
  change (∫ w, I w ∂ν (n+1)) = _
  rw [← hemp.integral_comp e.measurableEmbedding I]
  change (∫ w, (I ∘ e) w ∂(ν n).prod μ) = _
  rw [←hPI, integral_prod P hP]
  apply integral_congr_ae
  filter_upwards [hg] with z hz
  change (∫ x, inner ℝ (ψ z) (f x • Ξ (z,x)) ∂μ) =
    inner ℝ (ψ z) (∫ x, f x • Ξ (z,x) ∂μ)
  exact integral_inner hz _

theorem physical_sector_adjoint {n : ℕ} (f : PhysSpace → ℝ)
    (ψ : Sector n → E) (χ : Sector (n+1) → E)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 (ν n)) (hχ : MemLp χ 2 (ν (n+1)))
    (hB : Bosonic χ) :
    pairEnergy (create f ψ) χ = pairEnergy ψ (annihilate f χ) := by
  unfold pairEnergy create annihilate
  simp_rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
  rw [integral_const_mul, integral_const_mul, integral_finset_sum _ (fun i _ =>
    integrable_pair _ _ (placement_memLp_norm i f ψ hf hψ).1 hχ)]
  simp_rw [show ∀ i : Fin (n+1), (∫ w, inner ℝ (placement f ψ i w) (χ w) ∂ν (n+1)) =
      pairEnergy ψ (contraction f χ) from fun i => actual_placement_adjoint i f ψ χ hf hψ hχ hB]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (Real.sqrt (↑n+1))⁻¹ * (↑(n+1) * pairEnergy ψ (contraction f χ)) =
    Real.sqrt (↑n+1) * pairEnergy ψ (contraction f χ)
  push_cast
  have hs : 0 < Real.sqrt (↑n+1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have he : (Real.sqrt (↑n+1 : ℝ)) ^ 2 = ↑n+1 := Real.sq_sqrt (by positivity)
  field_simp
  rw [he]

/-- Quadratic polarization in sector coordinates. -/
theorem energy_add_scaled {n : ℕ} (u v : Sector n → E) (c : ℝ)
    (hu : MemLp u 2 (ν n)) (hv : MemLp v 2 (ν n)) :
    sectorEnergy (fun z => u z + c • v z) =
      sectorEnergy u + 2*c*pairEnergy u v + c^2*sectorEnergy v := by
  unfold sectorEnergy pairEnergy
  simp_rw [←real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  have huu : Integrable (fun z => inner ℝ (u z) (u z)) (ν n) := integrable_pair _ _ hu hu
  have hvv : Integrable (fun z => inner ℝ (v z) (v z)) (ν n) := integrable_pair _ _ hv hv
  have huv : Integrable (fun z => inner ℝ (u z) (v z)) (ν n) := integrable_pair _ _ hu hv
  have hvu : Integrable (fun z => inner ℝ (v z) (u z)) (ν n) := integrable_pair _ _ hv hu
  let L : Sector n → ℝ := fun z => inner ℝ (u z) (u z) + c * inner ℝ (u z) (v z)
  let R : Sector n → ℝ := fun z => c * inner ℝ (v z) (u z) + c * (c * inner ℝ (v z) (v z))
  have hL : Integrable L (ν n) := huu.add (huv.const_mul c)
  have hR : Integrable R (ν n) := (hvu.const_mul c).add ((hvv.const_mul c).const_mul c)
  change (∫ z, L z + R z ∂ν n) = _
  rw [integral_add hL hR]
  have heL : (∫ z, L z ∂ν n) =
      (∫ z, inner ℝ (u z) (u z) ∂ν n) + c * ∫ z, inner ℝ (u z) (v z) ∂ν n := by
    calc
      _ = (∫ z, inner ℝ (u z) (u z) ∂ν n) + (∫ z, c * inner ℝ (u z) (v z) ∂ν n) :=
        integral_add huu (huv.const_mul c)
      _ = _ := by rw [integral_const_mul]
  have heR : (∫ z, R z ∂ν n) =
      c * (∫ z, inner ℝ (v z) (u z) ∂ν n) + c * (c * ∫ z, inner ℝ (v z) (v z) ∂ν n) := by
    calc
      _ = (∫ z, c * inner ℝ (v z) (u z) ∂ν n) + (∫ z, c * (c * inner ℝ (v z) (v z)) ∂ν n) :=
        integral_add (hvu.const_mul c) ((hvv.const_mul c).const_mul c)
      _ = _ := by simp_rw [integral_const_mul]
  rw [heL, heR]
  simp_rw [real_inner_comm (v _) (u _)]
  ring

end NeutralFrohlichFock
