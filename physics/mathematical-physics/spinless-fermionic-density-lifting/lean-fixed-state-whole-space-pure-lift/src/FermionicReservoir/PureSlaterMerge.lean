import FermionicReservoir.RealCellSlater
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Actual single real amplitude combining the cell Slaters

The real countable sum-of-squares is formed as one signed amplitude, not
as an ensemble and not as a sum of amplitudes. Its square has exactly
the intended density. Variable cell weights remain supplied here; the
geometric weights, normalization at zero mass, and H¹ bound are not
this module's conclusions.
-/

open scoped BigOperators
open Filter MeasureTheory

namespace FermionicReservoir

noncomputable def signedQuadrature {κ : Type*} (f : κ → ℝ) : ℝ :=
  Real.sqrt (∑' k, (max (f k) 0)^2) -
  Real.sqrt (∑' k, (max (-f k) 0)^2)

theorem signedQuadrature_neg {κ : Type*} (f : κ → ℝ) :
    signedQuadrature (fun k => -f k) = -signedQuadrature f := by
  simp only [signedQuadrature, neg_neg]
  ring

theorem signedQuadrature_zero {κ : Type*} : signedQuadrature (fun _ : κ => 0) = 0 := by
  simp [signedQuadrature]

private theorem signedQuadrature_square_nonneg {κ : Type*} (f : κ → ℝ)
    (h : ∀ k, 0 ≤ f k) : (signedQuadrature f)^2 = ∑' k, (f k)^2 := by
  have hplus : (fun k => (max (f k) 0)^2) = fun k => (f k)^2 := by
    funext k
    rw [max_eq_left (h k)]
  have hminus : (fun k => (max (-f k) 0)^2) = fun _ => (0 : ℝ) := by
    funext k
    rw [max_eq_right (neg_nonpos.mpr (h k)), zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [signedQuadrature, hplus, hminus, tsum_zero, Real.sqrt_zero, sub_zero, Real.sq_sqrt]
  exact tsum_nonneg fun k => sq_nonneg (f k)

theorem signedQuadrature_square_of_orientation {κ : Type*} (f : κ → ℝ) (sign : ℝ)
    (hs : sign ^ 2 = 1) (hf : ∀ k, 0 ≤ sign * f k) :
    (signedQuadrature f)^2 = ∑' k, (f k)^2 := by
  have hsg : (sign - 1) * (sign + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hsg with h | h
  · have hone : sign = 1 := by linarith
    exact signedQuadrature_square_nonneg f (by simpa only [hone, one_mul] using hf)
  · have hmone : sign = -1 := by linarith
    have hneg (k : κ) : 0 ≤ -f k := by simpa only [hmone, neg_one_mul] using hf k
    have hs := signedQuadrature_square_nonneg (fun k => -f k) hneg
    simpa only [signedQuadrature_neg, neg_sq] using hs

section Cell

variable {κ Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]

noncomputable def mergeRealCDFSlaters {n : ℕ} (b : κ → ℝ × Y → ℝ) (c : κ → ℝ)
    (x : Fin (n+1) → ℝ × Y) : ℝ :=
  signedQuadrature (fun k => c k * realCDFSlater (ν := ν) (b k) x)

theorem mergeRealCDFSlaters_square {n : ℕ} (b : κ → ℝ × Y → ℝ) (c : κ → ℝ)
    (x : Fin (n+1) → ℝ × Y)
    (hc : ∀ k, 0 ≤ c k) (hb : ∀ k i, 0 ≤ b k (x i))
    (hI : ∀ k, Integrable (fun z => b k z ^ 2) (volume.prod ν))
    (hNorm : ∀ k, (∫ z, b k z ^ 2 ∂(volume.prod ν)) = 1) :
    (mergeRealCDFSlaters (ν := ν) b c x)^2 =
      ∑' k, (c k * realCDFSlater (ν := ν) (b k) x)^2 := by
  unfold mergeRealCDFSlaters
  let sign := axisOrderSign (fun i => (x i).1)
  apply signedQuadrature_square_of_orientation _ sign (axisOrderSign_sq _)
  intro k
  have h0 := realCDFSlater_common_orientation (b k) x (hb k) (hI k) (hNorm k)
  rw [show sign * (c k * realCDFSlater (ν := ν) (b k) x) =
    c k * (sign * realCDFSlater (ν := ν) (b k) x) by ring]
  exact mul_nonneg (hc k) h0

theorem mergeRealCDFSlaters_permute {n : ℕ} (b : κ → ℝ × Y → ℝ) (c : κ → ℝ)
    (x : Fin (n+1) → ℝ × Y) (σ : Equiv.Perm (Fin (n+1))) :
    mergeRealCDFSlaters (ν := ν) b c (x ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * mergeRealCDFSlaters (ν := ν) b c x := by
  unfold mergeRealCDFSlaters
  simp_rw [realCDFSlater_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h, signedQuadrature_neg]

theorem mergeRealCDFSlaters_eq_zero_of_all_cell_zero {n : ℕ} (b : κ → ℝ × Y → ℝ)
    (c : κ → ℝ) (x : Fin (n+1) → ℝ × Y)
    (hz : ∀ k, c k = 0 ∨ ∃ i, b k (x i) = 0) :
    mergeRealCDFSlaters (ν := ν) b c x = 0 := by
  have h : (fun k => c k * realCDFSlater (ν := ν) (b k) x) = fun _ => 0 := by
    funext k
    rcases hz k with hk | ⟨i, hi⟩
    · rw [hk, zero_mul]
    · rw [realCDFSlater_zero_of_amplitude_zero (b k) hi, mul_zero]
  rw [mergeRealCDFSlaters, h, signedQuadrature_zero]

theorem mergeRealCDFSlaters_slice_integral {n : ℕ} [Countable κ]
    (b : κ → ℝ × Y → ℝ) (c : κ → ℝ) (z : ℝ × Y)
    (hc : ∀ k, 0 ≤ c k) (hb : ∀ k z, 0 ≤ b k z)
    (hI : ∀ k, Integrable (fun z => b k z ^ 2) (volume.prod ν))
    (hNorm : ∀ k, (∫ z, b k z ^ 2 ∂(volume.prod ν)) = 1)
    (hTail : ∀ k, Integrable (fun y : Fin n → ℝ × Y =>
        (c k * realCDFSlater (ν := ν) (b k) (Fin.cons z y))^2)
      (Measure.pi fun _ : Fin n => volume.prod ν))
    (hSummable : Summable (fun k =>
      ∫ y : Fin n → ℝ × Y, (c k * realCDFSlater (ν := ν) (b k) (Fin.cons z y))^2
        ∂(Measure.pi fun _ : Fin n => volume.prod ν))) :
    ∫ y : Fin n → ℝ × Y, (mergeRealCDFSlaters (ν := ν) b c (Fin.cons z y))^2
        ∂(Measure.pi fun _ : Fin n => volume.prod ν) =
    ∑' k, ∫ y : Fin n → ℝ × Y, (c k * realCDFSlater (ν := ν) (b k) (Fin.cons z y))^2
        ∂(Measure.pi fun _ : Fin n => volume.prod ν) := by
  let μ : Measure (Fin n → ℝ × Y) :=
    Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)
  let F (k : κ) (y : Fin n → ℝ × Y) :=
    (c k * realCDFSlater (ν := ν) (b k) (Fin.cons z y))^2
  have hF (k : κ) : Integrable (F k) μ := hTail k
  have hFnorm : Summable fun k => ∫ y, ‖F k y‖ ∂μ := by
    have hnorm (k : κ) (y : Fin n → ℝ × Y) : ‖F k y‖ = F k y :=
      Real.norm_of_nonneg (show 0 ≤ F k y from sq_nonneg _)
    simp_rw [hnorm]
    exact hSummable
  calc
    _ = ∫ y, ∑' k, F k y ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y =>
        mergeRealCDFSlaters_square b c (Fin.cons z y) hc (fun k i => hb k _) hI hNorm)
    _ = _ := (integral_tsum_of_summable_integral_norm hF hFnorm).symm

end Cell

end FermionicReservoir
