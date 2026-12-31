import FermionicCompactness.FiniteCellApproximation
import FermionicCompactness.CellTranslationShear
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integrated positive translations control the actual piecewise means

The exact proof composes true cell variances with the true measure-preserving
difference shear. Its bound is a configuration tail plus the displacement
volume divided by the cell volume times the global translation cost.
The remaining geometry supplies the actual boxes and the remaining physical
estimate supplies the translation cost from genuine weak derivatives.
-/
open Set Filter MeasureTheory
open scoped ENNReal Function BigOperators
namespace FermionicCompactness

set_option maxHeartbeats 750000

variable {X K : Type*} [MeasurableSpace X] [Fintype K]
variable (μ : Measure X) [SigmaFinite μ]

theorem finiteCellApproximation_memLp (Q : K → Set X)
    (hQ : ∀ j, MeasurableSet (Q j)) (hF : ∀ j, μ (Q j) ≠ ∞) (u : X → ℝ) :
    MemLp (finiteCellApproximation (μ := μ) Q u) 2 μ := by
  unfold finiteCellApproximation
  exact memLp_finset_sum _ (fun j _ =>
    memLp_indicator_const 2 (hQ j) (cellMean (μ := μ) (Q j) u) (Or.inr (hF j)))

private theorem cell_pair_increment_ofReal (Q : Set X) (hQfin : μ Q ≠ ∞) (u : X → ℝ)
    (hu : Measurable u) (hIU : Integrable (fun x => u x^2) μ) :
    ENNReal.ofReal (∫ x in Q, ∫ y in Q, (u x-u y)^2 ∂μ ∂μ) =
      ∫⁻ x in Q, ∫⁻ y in Q, ENNReal.ofReal ((u y-u x)^2) ∂μ ∂μ := by
  let ρ := μ.restrict Q
  let Φ (p : X × X) := (u p.1-u p.2)^2
  have hMeas : Measurable Φ := (((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2)
  have hSqrt : Integrable (fun x => u x^2) ρ := hIU.integrableOn
  have hOne : Integrable (fun _ : X => (1 : ℝ)) ρ := integrableOn_const hQfin (by finiteness)
  have h1 : Integrable (fun p : X × X => u p.1^2) (ρ.prod ρ) := by
    simpa only [mul_one] using hSqrt.mul_prod hOne
  have h2 : Integrable (fun p : X × X => u p.2^2) (ρ.prod ρ) := by
    simpa only [one_mul] using hOne.mul_prod hSqrt
  have hΦI : Integrable Φ (ρ.prod ρ) := by
    refine ((h1.add h2).const_mul 2).mono' hMeas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => by
      change ‖(u p.1-u p.2)^2‖ ≤ 2*(u p.1^2+u p.2^2)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith only [sq_nonneg (u p.1+u p.2)]
  have hΦ0 : 0 ≤ᵐ[ρ.prod ρ] Φ := Eventually.of_forall (fun _ => sq_nonneg _)
  have hSwap (x y : X) : (u x-u y)^2 = (u y-u x)^2 := by ring
  calc
    _ = ENNReal.ofReal (∫ p, Φ p ∂(ρ.prod ρ)) :=
      congrArg ENNReal.ofReal (integral_prod Φ hΦI).symm
    _ = ∫⁻ p, ENNReal.ofReal (Φ p) ∂(ρ.prod ρ) := ofReal_integral_eq_lintegral_ofReal hΦI hΦ0
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Φ (x, y)) ∂ρ ∂ρ :=
      lintegral_prod _ (hMeas.ennreal_ofReal.aemeasurable)
    _ = _ := by simp only [Φ, hSwap, ρ]

variable [AddCommGroup X] [MeasurableAdd₂ X] [Measure.IsAddLeftInvariant μ]

theorem finiteCellApproximation_genuine_translation_bound
    (Q : K → Set X) (hQ : ∀ j, MeasurableSet (Q j)) (hD : Pairwise (Disjoint on Q))
    (v : ℝ) (hv : 0 < v) (hV : ∀ j, (μ (Q j)).toReal = v)
    (B : Set X) (hB : MeasurableSet B)
    (hDisp : ∀ j x y, x ∈ Q j → y ∈ Q j → y-x ∈ B)
    (u : X → ℝ) (hu : Measurable u) (hI : Integrable (fun x => u x^2) μ)
    (A : ℝ≥0∞) (hTrans : ∀ h ∈ B, (∫⁻ x, ENNReal.ofReal ((u (x+h)-u x)^2) ∂μ) ≤ A) :
    ENNReal.ofReal (∫ x, (u x-finiteCellApproximation (μ := μ) Q u x)^2 ∂μ) ≤
      ENNReal.ofReal (∫ x in (⋃ j, Q j)ᶜ, u x^2 ∂μ) +
      ENNReal.ofReal v⁻¹ * (μ B * A) := by
  let D (j : K) := ∫ x in Q j, ∫ y in Q j, (u x-u y)^2 ∂μ ∂μ
  let Z := (⋃ j, Q j)ᶜ
  have hVpos (j : K) : 0 < (μ (Q j)).toReal := (hV j).symm ▸ hv
  have hVfin (j : K) : μ (Q j) ≠ ∞ := by
    intro h
    have hp := hVpos j
    rw [h, ENNReal.toReal_top] at hp
    exact (lt_irrefl 0 hp).elim
  have hD0 (j : K) : 0 ≤ D j := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hZ0 : 0 ≤ ∫ x in Z, u x^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hInv : 0 ≤ v⁻¹ := inv_nonneg.mpr hv.le
  have hSum : 0 ≤ ∑ j, D j := Finset.sum_nonneg fun j _ => hD0 j
  have hL : (∑ j, ENNReal.ofReal (D j)) ≤ μ B * A := by
    calc
      _ = ∑ j, ∫⁻ x in Q j, ∫⁻ y in Q j, ENNReal.ofReal ((u y-u x)^2) ∂μ ∂μ :=
        Finset.sum_congr rfl fun j _ => cell_pair_increment_ofReal μ (Q j) (hVfin j) u hu hI
      _ ≤ ∫⁻ h in B, ∫⁻ x, ENNReal.ofReal ((u (x+h)-u x)^2) ∂μ ∂μ :=
        sum_cell_increments_le_translation_region μ Q hQ hD B hB hDisp u hu
      _ ≤ ∫⁻ _h in B, A ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hB] with h hh
        exact hTrans h hh
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  have hErr := finiteCellApproximation_error Q hQ hD hVpos hVfin u hu hI
  simp_rw [hV] at hErr
  change (∫ x, (u x-finiteCellApproximation (μ := μ) Q u x)^2 ∂μ) ≤
    (∫ x in Z, u x^2 ∂μ) + ∑ j, v⁻¹*D j at hErr
  rw [← Finset.mul_sum] at hErr
  calc
    _ ≤ ENNReal.ofReal ((∫ x in Z, u x^2 ∂μ) + v⁻¹*∑ j, D j) := ENNReal.ofReal_le_ofReal hErr
    _ = ENNReal.ofReal (∫ x in Z, u x^2 ∂μ) + ENNReal.ofReal v⁻¹*∑ j, ENNReal.ofReal (D j) := by
      rw [ENNReal.ofReal_add hZ0 (mul_nonneg hInv hSum), ENNReal.ofReal_mul hInv,
        ENNReal.ofReal_sum_of_nonneg (fun j _ => hD0 j)]
    _ ≤ _ := add_le_add_left (mul_le_mul_left' hL _) _

end FermionicCompactness
