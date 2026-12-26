import NativeFockR70
import NeutralFrohlichActualShiftedFieldBound

/-! Product-slice disjoint Gram theorem for actual shifted annihilation
columns in the finite Fock coordinate model. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section Slice
variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ξ : Measure Z) [SFinite μ] [SFinite ξ]

def sliceSmear (f : Y → ℝ) (g : Z × Y → E) (z : Z) : E := ∫ y, f y • g (z,y) ∂μ

theorem slice_memLp (g : Z × Y → E) (hg : MemLp g 2 (ξ.prod μ)) :
    ∀ᵐ z ∂ξ, MemLp (fun y => g (z,y)) 2 μ := by
  filter_upwards [(memLp_two_iff_integrable_sq_norm hg.1).1 hg |>.prod_right_ae,
    hg.1.prodMk_left] with z hz hm
  exact (memLp_two_iff_integrable_sq_norm hm).2 hz

theorem sliceSmear_memLp (f : Y → ℝ) (g : Z × Y → E)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 (ξ.prod μ)) :
    MemLp (sliceSmear μ f g) 2 ξ := by
  have ha : AEStronglyMeasurable (sliceSmear μ f g) ξ :=
    ((hf.1.comp_snd).smul hg.1).integral_prod_right'
  let k : Z → ℝ := fun z => (∫ y, ‖f y‖ ^ 2 ∂μ) * ∫ y, ‖g (z,y)‖ ^ 2 ∂μ
  have hk : Integrable k ξ :=
    ((memLp_two_iff_integrable_sq_norm hg.1).1 hg).integral_prod_left.const_mul _
  have hb : ∀ᵐ z ∂ξ, ‖sliceSmear μ f g z‖ ^ 2 ≤ k z := by
    filter_upwards [slice_memLp μ ξ g hg] with z hz
    exact real_smul_integral_sq_le μ f _ hf hz
  exact (memLp_two_iff_integrable_sq_norm ha).2
    (hk.mono' (ha.norm.pow 2) (by
      filter_upwards [hb] with z hz
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖sliceSmear μ f g z‖)] using hz))

/-- Operator-norm disjoint bound on actual coordinates, with no
Fock-field premise and no extra factor from number of particles. -/
theorem physical_product_disjoint_gram {ι : Type*} [Fintype ι]
    (s : ι → Set Y) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (h : ι → Fin 3 → Y → ℝ) (g : Z × Y → E)
    (hzero : ∀ i l y, y ∉ s i → h i l y = 0)
    (hh : ∀ i l, MemLp (h i l) 2 μ) (hg : MemLp g 2 (ξ.prod μ))
    (C : ℝ) (hC : 0 ≤ C)
    (htrace : ∀ i, ∑ l, (∫ y, ‖h i l y‖ ^ 2 ∂μ) ≤ C) :
    (∑ i, ∑ l, ∫ z, ‖sliceSmear μ (h i l) g z‖ ^ 2 ∂ξ) ≤
      C * ∫ w, ‖g w‖ ^ 2 ∂ξ.prod μ := by
  have hI (i : ι) (l : Fin 3) :
      Integrable (fun z => ‖sliceSmear μ (h i l) g z‖ ^ 2) ξ := by
    have hp := sliceSmear_memLp μ ξ (h i l) g (hh i l) hg
    exact (memLp_two_iff_integrable_sq_norm hp.1).1 hp
  have hG := (memLp_two_iff_integrable_sq_norm hg.1).1 hg
  have hsum : Integrable (fun z => ∑ i, ∑ l, ‖sliceSmear μ (h i l) g z‖ ^ 2) ξ :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun l _ => hI i l
  have hbound : ∀ᵐ z ∂ξ,
      (∑ i, ∑ l, ‖sliceSmear μ (h i l) g z‖ ^ 2) ≤ C * ∫ y, ‖g (z,y)‖ ^ 2 ∂μ := by
    filter_upwards [slice_memLp μ ξ g hg] with z hz
    exact actual_disjoint_block_gram_bound μ s hs hd h (fun y => g (z,y)) hzero hh hz C hC htrace
  have hcalc := integral_mono_ae hsum (hG.integral_prod_left.const_mul C) hbound
  have he :
      (∫ z, ∑ i, ∑ l, ‖sliceSmear μ (h i l) g z‖ ^ 2 ∂ξ) =
      ∑ i, ∑ l, ∫ z, ‖sliceSmear μ (h i l) g z‖ ^ 2 ∂ξ := by
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun l _ => hI i l)]
    exact Finset.sum_congr rfl (fun i _ => integral_finset_sum _ fun l _ => hI i l)
  rw [he, integral_const_mul, ←integral_prod _ hG] at hcalc
  exact hcalc

end Slice

/-- Smearing the actual shifted column gives the shifted annihilation
sector formula, with scalar shift the actual integral f L. -/
theorem actual_shifted_smear {n : ℕ} (f L : PhysSpace → ℝ)
    (u : Sector n → E) (v : Sector (n+1) → E)
    (hf : MemLp f 2 volume) (hL : MemLp L 2 volume) (hu : MemLp u 2 (ν n)) (hv : MemLp v 2 (ν (n+1))) :
    ∀ᵐ z ∂ν n,
      sliceSmear volume f (fun w : Sector n × PhysSpace => shiftedColumn L u v w.swap) z =
        annihilate f v z + (∫ y, f y * L y) • u z := by
  let p : Sector n × PhysSpace → E := fun w => v (Fin.cons w.2 w.1)
  let e := (MeasurableEquiv.prodComm : Sector n × PhysSpace ≃ᵐ PhysSpace × Sector n).trans (slot (0 : Fin (n+1))).symm
  have hemp : MeasurePreserving e ((ν n).prod (volume : Measure PhysSpace)) (ν (n+1)) :=
    ((slot_mp (0 : Fin (n+1))).symm _).comp Measure.measurePreserving_swap
  have hpe : p = v ∘ e := by
    funext w
    change v (Fin.cons w.2 w.1) = v (Fin.insertNth (0 : Fin (n+1)) w.2 w.1)
    rw [Fin.insertNth_zero]
    rfl
  have hp : MemLp p 2 ((ν n).prod (volume : Measure PhysSpace)) := by
    rw [hpe]
    exact hv.comp_measurePreserving hemp
  filter_upwards [slice_memLp volume (ν n) p hp] with z hz
  have hfv : Integrable (fun y => f y • p (z,y)) (volume : Measure PhysSpace) :=
    (hf.norm.integrable_mul hz.norm).mono' (hf.1.smul hz.1)
      (Filter.Eventually.of_forall fun _ => by simp only [norm_smul]; rfl)
  have hfL : Integrable (fun y => f y * L y) (volume : Measure PhysSpace) := hf.integrable_mul hL
  unfold sliceSmear annihilate contraction
  change (∫ y, f y • (Real.sqrt (n+1) • p (z,y) + L y • u z)) =
    Real.sqrt (n+1) • (∫ y, f y • p (z,y)) + (∫ y, f y * L y) • u z
  simp_rw [smul_add, smul_comm (f _) (Real.sqrt (n+1)), smul_smul (f _) (L _)]
  rw [integral_add (hfv.fun_smul _) (hfL.smul_const _), integral_smul, integral_smul_const]

end NeutralFrohlichFock
