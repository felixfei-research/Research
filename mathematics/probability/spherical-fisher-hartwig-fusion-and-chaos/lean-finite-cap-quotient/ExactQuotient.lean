import CapGram
import Mathlib.LinearAlgebra.Matrix.Diagonal

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate
noncomputable section
namespace SphericalFH

def scalarWeight (C : ℝ) (w : ℂ → ℝ) := fun z => C*w z

theorem partition_scalar {N : ℕ} (C : ℝ) (w : ℂ → ℝ) :
    partition (n := N) (scalarWeight C w) = Complex.ofReal (C^N) * partition (n := N) w := by
  unfold partition
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold vandermondeDensity scalarWeight
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_mul]
  ring

def capNormalizedGram {ι : Type*} [Fintype ι] (N : ℕ)
    (γ : ι → ℝ) (c : ι → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let d := Matrix.diagonal (fun i : Fin N => Complex.ofReal (Real.sqrt (capNorm N (chargeSum γ) i))⁻¹)
  d * originalGram (multiWeight N γ c) * d

theorem gram_quotient_exact {ι : Type*} [Fintype ι] (N : ℕ)
    (γ : ι → ℝ) (c : ι → ℂ)
    (hd : ∀ i : Fin N, 0 < capNorm N (chargeSum γ) i) :
    (capNormalizedGram N γ c).det =
      (originalGram (n := N) (multiWeight N γ c)).det /
        (originalGram (n := N) (capWeight N (chargeSum γ))).det := by
  unfold capNormalizedGram
  rw [Matrix.det_mul,Matrix.det_mul,capGram_diagonal,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [mul_comm _ (originalGram _).det, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hd i).le]; norm_cast

def microscopicInserted {ι : Type*} [Fintype ι] (N : ℕ) (γ : ι → ℝ) (c : ι → ℂ) :=
  fun z => microscopicBaseWeight N z * ∏ i, insertion (γ i) (zoomOut N z) (zoomOut N (c i))
def microscopicCapped (N : ℕ) (a : ℝ) :=
  fun z => microscopicBaseWeight N z * physicalCapFactor N a z

theorem finite_microscopic_eq5 {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N)
    (γ : ι → ℝ) (c : ι → ℂ)
    (hq : ∀ i j : Fin N, Integrable fun z : ℂ =>
        z ^ (i:ℕ)*conj z ^ (j:ℕ)*Complex.ofReal (multiWeight N γ c z))
    (hw : ∀ i j : Fin N, Integrable fun z : ℂ =>
        z ^ (i:ℕ)*conj z ^ (j:ℕ)*Complex.ofReal (capWeight N (chargeSum γ) z))
    (hd : ∀ i : Fin N, 0 < capNorm N (chargeSum γ) i) :
    partition (n := N) (microscopicInserted N γ c) /
      partition (n := N) (microscopicCapped N (chargeSum γ)) =
        Complex.ofReal ((locationPrefactor N γ c)^N) * (capNormalizedGram N γ c).det := by
  let C := Real.exp (-chargeSum γ) * (N:ℝ)^(chargeSum γ)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)
  have e₁ : microscopicInserted N γ c =
      scalarWeight (C*locationPrefactor N γ c) (multiWeight N γ c) :=
    funext (full_insertion_weight N hN γ c)
  have e₂ : microscopicCapped N (chargeSum γ) =
      scalarWeight C (capWeight N (chargeSum γ)) := funext (physical_cap_factor_exact N hN _)
  rw [e₁,e₂,partition_scalar,partition_scalar,gram_quotient_exact N γ c hd]
  rw [actual_vandermonde_gram_partition _ (fun z => by
      unfold multiWeight base radiusSq
      exact div_nonneg (Real.rpow_nonneg (by positivity) _) (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))) hq,
    actual_vandermonde_gram_partition _ (fun z => (capWeight_pos N (chargeSum γ) z).le) hw]
  have hC' : Complex.ofReal C ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hF : (Fintype.card (Equiv.Perm (Fin N)) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Fintype.card_pos (α := Equiv.Perm (Fin N)))
  have hdet : (originalGram (n := N) (capWeight N (chargeSum γ))).det ≠ 0 := by
    rw [capGram_diagonal,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (hd i).ne'
  push_cast
  field_simp
  ring
#print axioms finite_microscopic_eq5
end SphericalFH
end
