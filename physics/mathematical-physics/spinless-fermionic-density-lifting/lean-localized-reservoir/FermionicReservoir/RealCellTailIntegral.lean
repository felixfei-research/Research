import FermionicReservoir.RealCellSlater
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Actual real CDF cell square integrability in the particle tail

This discharges the single-cell square integrability input in the pure
Tonelli bridge. It uses the explicit real determinant and an integrable
tensor product, not an integrability assumption on the candidate state.
-/

open scoped BigOperators
open Filter MeasureTheory Set

namespace FermionicReservoir

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]

private theorem rawCellCDF_measurable (b : ℝ × Y → ℝ)
    (hI : Integrable (fun u => b u ^ 2) (volume.prod ν)) :
    Measurable (cumulative (axisMarginal (ν := ν) b)) := by
  have hRawI : Integrable (axisMarginal (ν := ν) b) volume := hI.integral_prod_left
  have hp (t : ℝ) : 0 ≤ axisMarginal (ν := ν) b t :=
    integral_nonneg (fun y => sq_nonneg (b (t,y)))
  refine Monotone.measurable ?_
  intro a t hat
  exact setIntegral_mono_set hRawI.integrableOn (Eventually.of_forall hp)
      (ae_of_all _ (Set.Iic_subset_Iic.mpr hat))

theorem realCDFSlater_measurable {n : ℕ} (b : ℝ × Y → ℝ) (hb : Measurable b)
    (hI : Integrable (fun u => b u ^ 2) (volume.prod ν)) :
    Measurable (realCDFSlater (ν := ν) (n := n) b) := by
  let P := cumulative (axisMarginal (ν := ν) b)
  have hP := rawCellCDF_measurable b hI
  have hB : Measurable (fun x : Fin (n+1) → ℝ × Y => ∏ i, b (x i)) :=
    Finset.measurable_fun_prod _ (fun i _ => hb.comp (measurable_pi_apply i))
  have hcoord (i : Fin (n+1)) :
      Measurable (fun x : Fin (n+1) → ℝ × Y => P (x i).1) :=
    hP.comp (measurable_fst.comp (measurable_pi_apply i))
  have hterm (i j : Fin (n+1)) : Measurable (fun x : Fin (n+1) → ℝ × Y =>
    2 * Real.sin (Real.pi * (P (x j).1 - P (x i).1))) := by
    exact measurable_const.mul (Real.continuous_sin.measurable.comp
      (measurable_const.mul ((hcoord j).sub (hcoord i))))
  have hProd : Measurable (fun x : Fin (n+1) → ℝ × Y =>
    ∏ i, ∏ j ∈ Finset.Ioi i, (2 * Real.sin (Real.pi * (P (x j).1 - P (x i).1)))) :=
    Finset.measurable_fun_prod _ (fun i _ =>
      Finset.measurable_fun_prod _ (fun j _ => hterm i j))
  change Measurable (fun x : Fin (n+1) → ℝ × Y =>
    (Real.sqrt (Nat.factorial (n+1) : ℝ))⁻¹ * (∏ i, b (x i)) *
      ∏ i, ∏ j ∈ Finset.Ioi i, (2 * Real.sin (Real.pi * (P (x j).1 - P (x i).1))))
  exact (measurable_const.mul hB).mul hProd

noncomputable def realCellTailEnvelope (n : ℕ) : ℝ :=
  ((Real.sqrt (Nat.factorial (n+1) : ℝ))⁻¹)^2 *
    ∏ i : Fin (n+1), ∏ _j ∈ Finset.Ioi i, (4 : ℝ)

theorem realCDFSlater_sq_le_tailEnvelope {n : ℕ} (b : ℝ × Y → ℝ)
    (z : ℝ × Y) (y : Fin n → ℝ × Y) :
    (realCDFSlater (ν := ν) b (Fin.cons z y))^2 ≤
      (realCellTailEnvelope n * b z^2) * ∏ i, b (y i)^2 := by
  let P := cumulative (axisMarginal (ν := ν) b)
  let x : Fin (n+1) → ℝ × Y := Fin.cons z y
  let a := (Real.sqrt (Nat.factorial (n+1) : ℝ))⁻¹
  let S : Fin (n+1) → Fin (n+1) → ℝ := fun i j =>
    2 * Real.sin (Real.pi * (P (x j).1 - P (x i).1))
  have hB : (∏ i, b (x i))^2 = b z^2 * ∏ i, b (y i)^2 := by
    rw [← Finset.prod_pow, Fin.prod_univ_succ]
    simp [x]
  have hs (i j : Fin (n+1)) : (S i j)^2 ≤ 4 := by
    dsimp [S]
    nlinarith [Real.sin_sq_le_one (Real.pi * (P (x j).1 - P (x i).1))]
  have hprod : (∏ i, ∏ j ∈ Finset.Ioi i, S i j)^2 ≤
      ∏ i : Fin (n+1), ∏ _j ∈ Finset.Ioi i, (4 : ℝ) := by
    simp_rw [← Finset.prod_pow]
    exact Finset.prod_le_prod
      (fun _i _ => Finset.prod_nonneg fun _j _ => sq_nonneg _)
      (fun i _ => Finset.prod_le_prod (fun _j _ => sq_nonneg _) (fun j _ => hs i j))
  change ((a * (∏ i, b (x i))) * ∏ i, ∏ j ∈ Finset.Ioi i, S i j)^2 ≤ _
  calc
    _ = (a^2 * (∏ i, b (x i))^2) * (∏ i, ∏ j ∈ Finset.Ioi i, S i j)^2 := by
      rw [mul_pow, mul_pow]
    _ ≤ (a^2 * (∏ i, b (x i))^2) *
        (∏ i : Fin (n+1), ∏ _j ∈ Finset.Ioi i, (4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by rw [hB]; unfold realCellTailEnvelope; dsimp only [a]; ring

theorem realCDFSlater_sq_integrable_tail {n : ℕ} (b : ℝ × Y → ℝ) (hb : Measurable b)
    (hI : Integrable (fun u => b u ^ 2) (volume.prod ν)) (z : ℝ × Y) :
    Integrable (fun y : Fin n → ℝ × Y => (realCDFSlater (ν := ν) b (Fin.cons z y))^2)
      (Measure.pi fun _ : Fin n => volume.prod ν) := by
  have hcons : Measurable (fun y : Fin n → ℝ × Y =>
      (Fin.cons z y : Fin (n+1) → ℝ × Y)) := by
    rw [measurable_pi_iff]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using
        (measurable_const : Measurable fun _ : Fin n → ℝ × Y => z)
    · simpa only [Fin.cons_succ] using (measurable_pi_apply j :
        Measurable (fun y : Fin n → ℝ × Y => y j))
  have hMeas := ((realCDFSlater_measurable (n := n) b hb hI).comp hcons).pow_const 2
  refine ((Integrable.fintype_prod (fun _ : Fin n => hI)).const_mul
    (realCellTailEnvelope n * b z^2)).mono' hMeas.aestronglyMeasurable ?_
  exact ae_of_all _ (fun y => by
    change ‖(realCDFSlater (ν := ν) b (Fin.cons z y))^2‖ ≤
      (realCellTailEnvelope n * b z^2) * ∏ i, b (y i)^2
    rw [Real.norm_of_nonneg (sq_nonneg (realCDFSlater (ν := ν) b (Fin.cons z y)))]
    exact realCDFSlater_sq_le_tailEnvelope b z y)

end FermionicReservoir
