import GinibreGramBridge
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential

open Matrix NormedSpace
open scoped Topology BigOperators Matrix.Norms.L2Operator

namespace GinibreWall

theorem poly_eq_exp (n : ℕ) (u : ℝ) :
    poly n (coeff u) = exp ℂ ((-(u:ℂ)*Complex.I) • shift n) := by
  rw [exp_eq_tsum]
  change poly n (coeff u) = ∑' k : ℕ, ((k.factorial:ℂ)⁻¹) •
    (((-(u:ℂ)*Complex.I) • shift n)^k)
  rw [tsum_eq_sum (s := Finset.range n)]
  · unfold poly
    apply Finset.sum_congr rfl
    intro m _
    rw [smul_pow, smul_smul]
    simp only [coeff, div_eq_mul_inv, mul_comm]
  · intro k hk
    have hkn : n ≤ k := by simpa [Finset.mem_range, not_lt] using hk
    have hzero : shift n ^ k = 0 := by
      calc
        _ = shift n ^ (n + (k-n)) := by rw [Nat.add_sub_of_le hkn]
        _ = _ := by rw [pow_add, shift_nilpotent, zero_mul]
    rw [smul_pow,hzero,smul_zero,smul_zero]


theorem diagonal_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) :
    ‖Matrix.diagonal f‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  change ‖(EuclideanSpace.equiv ι ℂ).symm (diagonal f *ᵥ x)‖ ≤ C * ‖x‖
  have he : ‖(EuclideanSpace.equiv ι ℂ).symm (diagonal f *ᵥ x)‖^2 ≤ (C * ‖x‖)^2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change ‖(diagonal f *ᵥ x) i‖^2 ≤ C^2 * ‖x i‖^2
    rw [Matrix.mulVec_diagonal]
    change ‖f i * x i‖^2 ≤ C^2 * ‖x i‖^2
    rw [norm_mul, mul_pow]
    gcongr
    exact hf i
  nlinarith [norm_nonneg ((EuclideanSpace.equiv ι ℂ).symm (diagonal f *ᵥ x)),
    mul_nonneg hC (norm_nonneg x)]

theorem shift_gram_diagonal (n : ℕ) :
    (shift n).conjTranspose * shift n =
      (diagonal (fun j : Fin n => (2 * (j.val:ℝ) / n : ℝ))).map Complex.ofReal := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val = 0
    · simp [Matrix.diagonal_apply_eq,shift,hi]
    · let k : Fin n := ⟨i.val-1, by have := i.isLt; omega⟩
      have hk : i.val = k.val+1 := by dsimp [k]; omega
      rw [Finset.sum_eq_single k]
      · simp only [shift, hk, if_true, Complex.star_def, Complex.conj_ofReal,
          Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
        rw [← sq, Real.sq_sqrt (by positivity)]
      · intro l _ hl
        have h : i.val ≠ l.val+1 := by
          intro hh
          exact hl (Fin.ext (by omega))
        simp [shift,h]
      · simp
  · rw [Matrix.diagonal_apply_ne _ hij, Complex.ofReal_zero]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : i.val = k.val+1
    · have hkj : j.val ≠ k.val+1 := fun hj => hij (Fin.ext (by omega))
      simp [shift,hkj]
    · simp [shift,hki]

theorem shift_norm_bound (n : ℕ) : ‖shift n‖ ≤ Real.sqrt 2 := by
  have h := diagonal_norm_bound (fun j : Fin n => ((2 * (j.val:ℝ) / n : ℝ) : ℂ)) 2
    (by norm_num) (fun i => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
      apply (div_le_iff₀ hn).2
      gcongr
      exact_mod_cast i.isLt.le)
  have he : (shift n).conjTranspose * shift n =
      diagonal (fun j : Fin n => ((2 * (j.val:ℝ) / n : ℝ) : ℂ)) := by
    rw [shift_gram_diagonal]
    ext i j
    by_cases hh : i = j
    · subst j; simp
    · simp [Matrix.diagonal_apply_ne _ hh]
  rw [← he, Matrix.l2_opNorm_conjTranspose_mul_self] at h
  have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  nlinarith [norm_nonneg (shift n), Real.sqrt_nonneg 2]


noncomputable def scalarTaylorTail (R : ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, R^(k+m) / ((k+m).factorial:ℝ)

theorem scalarTaylor_summable (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun k : ℕ => R^k/(k.factorial:ℝ)) := by
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, div_eq_mul_inv, mul_comm] using
    (norm_expSeries_summable' (𝕂 := ℝ) R)

theorem scalarTaylorTail_tendsto (R : ℝ) (hR : 0 ≤ R) :
    Filter.Tendsto (scalarTaylorTail R) Filter.atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun k => R^k/(k.factorial:ℝ)
  have hf := scalarTaylor_summable R hR
  have hconv := hf.hasSum.tendsto_sum_nat
  have he (m : ℕ) : scalarTaylorTail R m = (∑' k, f k) - ∑ k ∈ Finset.range m, f k := by
    have e := hf.sum_add_tsum_nat_add m
    unfold scalarTaylorTail
    change (∑' k : ℕ, f (k+m)) = _
    linarith
  rw [show scalarTaylorTail R = (fun m => (∑' k, f k) - ∑ k ∈ Finset.range m, f k) from funext he]
  exact sub_self (∑' k, f k) ▸ (tendsto_const_nhds.sub hconv)

set_option maxHeartbeats 600000 in
theorem exp_taylor_tail_norm (n m : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (R : ℝ) (hR : ‖A‖ ≤ R) :
    ‖exp ℂ A - ∑ k ∈ Finset.range m, ((k.factorial:ℂ)⁻¹) • A^k‖ ≤
      scalarTaylorTail R m := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let f : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k => ((k.factorial:ℂ)⁻¹) • A^k
  have hs : Summable f := expSeries_summable' _
  have hsN : Summable (fun k => ‖f k‖) := norm_expSeries_summable' _
  have hs1 : Summable (fun k => ‖f (k+m)‖) := (summable_nat_add_iff m).2 hsN
  have hs2 : Summable (fun k : ℕ => R^(k+m) / ((k+m).factorial:ℝ)) :=
    (summable_nat_add_iff m).2 (scalarTaylor_summable R ((norm_nonneg _).trans hR))
  have he : exp ℂ A - (∑ k ∈ Finset.range m, f k) = ∑' k : ℕ, f (k+m) := by
    rw [exp_eq_tsum]
    change (∑' k, f k) - (∑ k ∈ Finset.range m, f k) = _
    rw [← hs.sum_add_tsum_nat_add m, add_sub_cancel_left]
  change ‖exp ℂ A - (∑ k ∈ Finset.range m, f k)‖ ≤ _
  rw [he]
  refine (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_mono hs2 ?_)
  intro k
  dsimp [f]
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hR _)) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- All exact finite Hermite translations admit the same Taylor tail on any
fixed compact wall-distance interval, independently of the matrix dimension. -/
theorem hermite_exp_uniform_tail (n m : ℕ) (hn : 0 < n) (u L : ℝ) (hu : |u| ≤ L) :
    ‖poly n (coeff u) -
        ∑ k ∈ Finset.range m, coeff u k • (shift n)^k‖ ≤
      scalarTaylorTail (L*Real.sqrt 2) m := by
  rw [poly_eq_exp]
  have he (k : ℕ) : coeff u k • shift n ^ k = ((k.factorial:ℂ)⁻¹) •
      (((-(u:ℂ)*Complex.I) • shift n)^k) := by
    rw [smul_pow,smul_smul,coeff,div_eq_mul_inv,mul_comm]
  simp_rw [he]
  apply exp_taylor_tail_norm n m hn
  rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul hu (shift_norm_bound n) (norm_nonneg _) (abs_nonneg _ |>.trans hu)

#print axioms poly_eq_exp
#print axioms shift_norm_bound
#print axioms hermite_exp_uniform_tail
#print axioms scalarTaylorTail_tendsto
end GinibreWall
