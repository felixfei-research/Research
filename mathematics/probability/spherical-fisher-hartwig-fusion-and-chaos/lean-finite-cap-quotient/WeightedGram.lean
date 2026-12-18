import GramIdentity
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate
noncomputable section
namespace SphericalFH

def weightedMon {n : ℕ} (w : ℂ → ℝ) (i : Fin n) (z : ℂ) : ℂ :=
  z ^ (i:ℕ) * Complex.ofReal (Real.sqrt (w z))
def vandermondeDensity {n : ℕ} (w : ℂ → ℝ) (z : Fin n → ℂ) : ℝ :=
  ‖(Matrix.vandermonde z).det‖^2 * ∏ i, w (z i)

theorem weightedMon_det_sq {n : ℕ} (w : ℂ → ℝ) (hw : ∀ z, 0 ≤ w z) (z : Fin n → ℂ) :
    (vandermondeDensity w z : ℂ) = (vals (weightedMon w) z).det *
      conj ((vals (weightedMon w) z).det) := by
  have hmat : vals (weightedMon w) z =
      Matrix.of (fun i j => Complex.ofReal (Real.sqrt (w (z j))) * (Matrix.vandermonde z).transpose i j) := by
    ext i j
    simp [vals,weightedMon,Matrix.vandermonde,mul_comm]
  rw [hmat,Matrix.det_mul_row,Matrix.det_transpose,Complex.mul_conj, ← Complex.sq_norm]
  unfold vandermondeDensity
  congr 1
  rw [norm_mul,norm_prod,mul_pow,← Finset.prod_pow]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hw _)]
  ring

def originalGram {n : ℕ} (w : ℂ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ∫ z : ℂ, z^(i:ℕ) * conj z^(j:ℕ) * Complex.ofReal (w z)
def partition {n : ℕ} (w : ℂ → ℝ) : ℂ :=
  ∫ z : Fin n → ℂ, Complex.ofReal (vandermondeDensity w z)
    ∂(Measure.pi fun _ => (volume : Measure ℂ))

theorem actual_vandermonde_gram_partition {n : ℕ} (w : ℂ → ℝ)
    (hw : ∀ z, 0 ≤ w z)
    (hi : ∀ i j : Fin n, Integrable (fun z : ℂ =>
       z^(i:ℕ) * conj z^(j:ℕ) * Complex.ofReal (w z))) :
    partition (n := n) w = (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * (originalGram (n := n) w).det := by
  have hp (i j : Fin n) (z : ℂ) :
      weightedMon w i z * star (weightedMon w j z) =
      z^(i:ℕ) * conj z^(j:ℕ) * Complex.ofReal (w z) := by
    unfold weightedMon
    rw [Complex.star_def,map_mul,map_pow,Complex.conj_ofReal]
    have H : Complex.ofReal (Real.sqrt (w z))*Complex.ofReal (Real.sqrt (w z)) =
        Complex.ofReal (w z) := by rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hw z)]
    linear_combination (z^(i:ℕ)*conj z^(j:ℕ))*H
  have hD (z : Fin n → ℂ) :
     (vals (fun i x => star (weightedMon w i x)) z).det =
       star ((vals (weightedMon w) z).det) := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_transpose]
    rfl
  have hh : ∀ i j : Fin n, Integrable (fun z => weightedMon w i z * star (weightedMon w j z)) := by
    intro i j; simpa only [hp] using hi i j
  unfold partition
  simp_rw [weightedMon_det_sq w hw,← Complex.star_def,← hD]
  rw [andreief volume _ _ hh]
  congr 2
  ext i j
  unfold gram originalGram
  exact integral_congr_ae (Filter.Eventually.of_forall (hp i j))
#print axioms actual_vandermonde_gram_partition
end SphericalFH
end
