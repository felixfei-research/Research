import FermionicReservoir.PureSlaterMerge
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pointwise finite-cell energy inequality for the countable signed real Slater

At two configurations only their finite union of active cells is needed.
This pointwise mechanism avoids assuming an infinite-dimensional chain
rule: once the component L² differences are controlled, integrate this
through the literal Slater merge. No distributional derivative asserted.
-/

open scoped BigOperators
open Filter MeasureTheory

namespace FermionicReservoir

private theorem finiteQuadrature_absDiff_le {κ : Type*} (s : Finset κ)
    (p q f g : κ → ℝ) (hc : ∀ k ∈ s, |p k - q k| ≤ |f k - g k|) :
    |Real.sqrt (∑ k ∈ s, (p k)^2) - Real.sqrt (∑ k ∈ s, (q k)^2)| ≤
      Real.sqrt (∑ k ∈ s, (f k - g k)^2) := by
  classical
  let P : EuclideanSpace ℝ s := WithLp.toLp 2 (fun i : s => p i)
  let Q : EuclideanSpace ℝ s := WithLp.toLp 2 (fun i : s => q i)
  have hp : ‖P‖ = Real.sqrt (∑ k ∈ s, (p k)^2) := by
    rw [EuclideanSpace.norm_eq, Finset.univ_eq_attach]
    simp only [P, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_attach s (fun k : κ => (p k)^2)]
  have hq : ‖Q‖ = Real.sqrt (∑ k ∈ s, (q k)^2) := by
    rw [EuclideanSpace.norm_eq, Finset.univ_eq_attach]
    simp only [Q, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_attach s (fun k : κ => (q k)^2)]
  rw [← hp, ← hq]
  apply (abs_norm_sub_norm_le P Q).trans
  rw [EuclideanSpace.norm_eq, Finset.univ_eq_attach]
  apply Real.sqrt_le_sqrt
  simp only [P, Q, PiLp.sub_apply, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_attach s (fun k : κ => (p k-q k)^2)]
  apply Finset.sum_le_sum
  intro k hk
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (p k - q k)) (hc k hk) 2

private theorem signedQuadrature_finite {κ : Type*} (s : Finset κ) (f : κ → ℝ)
    (hf : ∀ k ∉ s, f k = 0) :
    signedQuadrature f =
    Real.sqrt (∑ k ∈ s, (max (f k) 0)^2) -
      Real.sqrt (∑ k ∈ s, (max (-f k) 0)^2) := by
  have h₁ : (∑' k, (max (f k) 0)^2) = ∑ k ∈ s, (max (f k) 0)^2 :=
    tsum_eq_sum fun k hk => by simp [hf k hk]
  have h₂ : (∑' k, (max (-f k) 0)^2) = ∑ k ∈ s, (max (-f k) 0)^2 :=
    tsum_eq_sum fun k hk => by simp [hf k hk]
  rw [signedQuadrature, h₁, h₂]

theorem signedQuadrature_diff_sq_le {κ : Type*} (s : Finset κ) (f g : κ → ℝ)
    (hf : ∀ k ∉ s, f k = 0) (hg : ∀ k ∉ s, g k = 0) :
    (signedQuadrature f - signedQuadrature g)^2 ≤ 4 * ∑ k ∈ s, (f k - g k)^2 := by
  let A := Real.sqrt (∑ k ∈ s, (max (f k) 0)^2)
  let B := Real.sqrt (∑ k ∈ s, (max (-f k) 0)^2)
  let C := Real.sqrt (∑ k ∈ s, (max (g k) 0)^2)
  let D := Real.sqrt (∑ k ∈ s, (max (-g k) 0)^2)
  let E := ∑ k ∈ s, (f k - g k)^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAC : |A - C| ≤ Real.sqrt E :=
    finiteQuadrature_absDiff_le s (fun k => max (f k) 0) (fun k => max (g k) 0)
      f g (fun k _ => abs_max_sub_max_le_abs _ _ _)
  have hBD : |B - D| ≤ Real.sqrt E :=
    finiteQuadrature_absDiff_le s (fun k => max (-f k) 0) (fun k => max (-g k) 0)
      f g (fun k _ => by
        simpa only [neg_sub_neg, abs_sub_comm (g k) (f k)] using
          abs_max_sub_max_le_abs (-f k) (-g k) 0)
  have h : |(A-B) - (C-D)| ≤ 2 * Real.sqrt E := by
    rw [show (A-B) - (C-D) = (A-C) + -(B-D) by ring]
    calc
      _ ≤ |A-C| + |-(B-D)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; linarith
  rw [signedQuadrature_finite s f hf, signedQuadrature_finite s g hg]
  change ((A-B) - (C-D))^2 ≤ 4 * E
  calc
    _ = |(A-B) - (C-D)|^2 := (sq_abs _).symm
    _ ≤ (2 * Real.sqrt E)^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hE]; norm_num

theorem mergeRealCDFSlaters_diff_sq_le {κ Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SigmaFinite ν] {n : ℕ} (s : Finset κ)
    (b : κ → ℝ × Y → ℝ) (c : κ → ℝ) (x y : Fin (n+1) → ℝ × Y)
    (hx : ∀ k ∉ s, c k = 0 ∨ ∃ i, b k (x i) = 0)
    (hy : ∀ k ∉ s, c k = 0 ∨ ∃ i, b k (y i) = 0) :
    (mergeRealCDFSlaters (ν := ν) b c x - mergeRealCDFSlaters (ν := ν) b c y)^2 ≤
      4 * ∑ k ∈ s, (c k * realCDFSlater (ν := ν) (b k) x -
        c k * realCDFSlater (ν := ν) (b k) y)^2 := by
  unfold mergeRealCDFSlaters
  apply signedQuadrature_diff_sq_le
  · intro k hk
    rcases hx k hk with hz | ⟨i, hz⟩
    · rw [hz, zero_mul]
    · rw [realCDFSlater_zero_of_amplitude_zero (b k) hz, mul_zero]
  · intro k hk
    rcases hy k hk with hz | ⟨i, hz⟩
    · rw [hz, zero_mul]
    · rw [realCDFSlater_zero_of_amplitude_zero (b k) hz, mul_zero]

end FermionicReservoir
