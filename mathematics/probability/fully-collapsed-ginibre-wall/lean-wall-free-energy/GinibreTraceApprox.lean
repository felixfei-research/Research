import GinibreLogDet
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators ComplexOrder
open Matrix Finset

namespace GinibreWall

theorem trace_pow_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hx : X.IsHermitian) (m : ℕ) :
    (X^m).trace.re = ∑ i, (hx.eigenvalues i)^m := by
  let U : Matrix ι ι ℂ := hx.eigenvectorUnitary
  let V : Matrix ι ι ℂ := star U
  let E : Matrix ι ι ℂ := diagonal fun i => (hx.eigenvalues i : ℂ)
  have huv : U * V = 1 := unitary.coe_mul_star_self hx.eigenvectorUnitary
  have hvu : V * U = 1 := unitary.coe_star_mul_self hx.eigenvectorUnitary
  have hex : X = U * E * V := hx.spectral_theorem
  have hp (m : ℕ) : X^m = U * E^m * V := by
    induction m with
    | zero => simpa using huv.symm
    | succ m ih =>
      calc
        X^(m+1) = (U * E^m * V) * (U * E * V) := by rw [pow_succ,ih]; congr 1
        _ = U * (E^m * (V * U) * E) * V := by simp only [Matrix.mul_assoc]
        _ = U * E^(m+1) * V := by rw [hvu, mul_one, pow_succ]
  rw [hp, trace_mul_comm, ← Matrix.mul_assoc, hvu, one_mul]
  have he : E^m = diagonal (fun i => (((hx.eigenvalues i)^m:ℝ):ℂ)) := by
    change (diagonalRingHom ι ℂ (fun i => (hx.eigenvalues i : ℂ))) ^ m =
      diagonalRingHom ι ℂ (fun i => (((hx.eigenvalues i)^m:ℝ):ℂ))
    rw [← map_pow]
    congr 1
    funext i
    exact (Complex.ofReal_pow _ _).symm
  rw [he, trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re]

/-- Uniform scalar polynomial approximation transfers to the *actual*
normalized log-determinant and normalized matrix power traces. -/
theorem normalized_logDet_power_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {X : Matrix ι ι ℂ} (hx : X.PosDef)
    (d : ℕ) (a : ℕ → ℝ) (eps : ℝ)
    (happrox : ∀ i, |Real.log (hx.isHermitian.eigenvalues i) -
        (∑ m ∈ range d, a m * (hx.isHermitian.eigenvalues i)^m)| ≤ eps) :
    |Real.log ‖X.det‖ / (Fintype.card ι : ℝ) -
        (∑ m ∈ range d, a m * (X^m).trace.re) / (Fintype.card ι : ℝ)| ≤ eps := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [logDet_eq_sum_log hx, ← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  simp_rw [trace_pow_spectral hx.isHermitian, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |Real.log (hx.isHermitian.eigenvalues i) -
         (∑ m ∈ range d, a m * (hx.isHermitian.eigenvalues i)^m)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : ι, eps := sum_le_sum (fun i _ => happrox i)
    _ = _ := by simp [mul_comm]

#print axioms trace_pow_spectral
#print axioms normalized_logDet_power_approx
end GinibreWall
