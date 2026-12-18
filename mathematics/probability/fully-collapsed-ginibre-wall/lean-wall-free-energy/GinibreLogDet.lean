import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators ComplexOrder
open Matrix

namespace GinibreWall

theorem logDet_eq_sum_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.PosDef) :
    Real.log ‖X.det‖ = ∑ i, Real.log (hX.isHermitian.eigenvalues i) := by
  rw [hX.isHermitian.det_eq_prod_eigenvalues, norm_prod]
  change Real.log (∏ i, ‖(hX.isHermitian.eigenvalues i : ℂ)‖) = _
  have hh (i : ι) : ‖(hX.isHermitian.eigenvalues i : ℂ)‖ =
      hX.isHermitian.eigenvalues i := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hX.eigenvalues_pos i)]
  simp_rw [hh]
  exact Real.log_prod _ _ (fun i _ => (hX.eigenvalues_pos i).ne')

/-- Determinant control for adding a PSD matrix to the identity.
This is the spectral step of Gram truncation in the Ginibre probability proof. -/
theorem logDet_one_add_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    0 ≤ Real.log ‖(1 + H).det‖ ∧ Real.log ‖(1 + H).det‖ ≤ H.trace.re := by
  let U : Matrix ι ι ℂ := hH.isHermitian.eigenvectorUnitary
  let e : ι → ℝ := hH.isHermitian.eigenvalues
  let D : Matrix ι ι ℂ := diagonal fun i => (e i : ℂ)
  have hU : U * star U = 1 := unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  have heq : H = U * D * star U := hH.isHermitian.spectral_theorem
  have hf : 1 + H = U * (1+D) * star U := by
    rw [mul_add, add_mul, mul_one, hU, ← heq]
  have hd : (1+H).det = ∏ i, ((1+e i:ℝ):ℂ) := by
    rw [hf, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, hU, Matrix.det_one, one_mul]
    rw [show 1+D = diagonal (fun i => ((1+e i:ℝ):ℂ)) by
      ext i j
      by_cases h : i = j
      · subst j; simp [D]
      · simp [D, h, Matrix.one_apply]]
    exact Matrix.det_diagonal
  have hpos (i : ι) : 0 < 1+e i := by have hi := hH.eigenvalues_nonneg i; dsimp [e]; linarith
  have hlog : Real.log ‖(1 + H).det‖ = ∑ i, Real.log (1+e i) := by
    rw [hd, norm_prod]
    simp_rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos _)]
    exact Real.log_prod _ _ (fun i _ => (hpos i).ne')
  have ht : H.trace.re = ∑ i, e i := by
    rw [hH.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp [e]
  rw [hlog,ht]
  constructor
  · apply Finset.sum_nonneg
    intro i _
    exact Real.log_nonneg (by have hi := hH.eigenvalues_nonneg i; dsimp [e]; linarith)
  · apply Finset.sum_le_sum
    intro i _
    simpa using Real.log_le_sub_one_of_pos (hpos i)


theorem diag_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (i : ι) : 0 ≤ (H i i).re := by
  have h := hH.re_dotProduct_nonneg (Pi.single i 1)
  have hs : star (Pi.single i (1:ℂ) : ι → ℂ) = Pi.single i (1:ℂ) := by
    ext j
    by_cases hji : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hji, hji]
  rw [hs] at h
  simpa using h

/-- The logarithmic truncation estimate in an eigenbasis of the truncated matrix. -/
theorem logDet_diagonal_add_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (H : Matrix ι ι ℂ) (hH : H.PosSemidef)
    (c : ℝ) (hc : 0 < c) (he : ∀ i, c ≤ e i) :
    let X := diagonal fun i => (e i : ℂ)
    let d := Real.log ‖(X+H).det‖ - Real.log ‖X.det‖
    0 ≤ d ∧ d ≤ c⁻¹ * H.trace.re := by
  dsimp
  let X : Matrix ι ι ℂ := diagonal fun i => (e i : ℂ)
  let D : Matrix ι ι ℂ := diagonal fun i => (Real.sqrt (e i) : ℂ)
  let Q : Matrix ι ι ℂ := diagonal fun i => ((Real.sqrt (e i))⁻¹ : ℝ)
  have hpos (i : ι) : 0 < e i := hc.trans_le (he i)
  have hD : D * D = X := by
    dsimp only [D]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hpos i).le]
  have hDQ : D * Q = 1 := by
    dsimp only [D,Q]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    push_cast
    exact mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 (hpos i)).ne')
  have hQD : Q * D = 1 := by
    have hcom : Q * D = D * Q := by
      dsimp only [D,Q]
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    exact hcom.trans hDQ
  have hQ : Q.conjTranspose = Q := by
    simp [Q, diagonal_conjTranspose]
  let K := Q * H * Q
  have hK : K.PosSemidef := by
    simpa only [hQ] using hH.conjTranspose_mul_mul_same Q
  have hfac : X + H = D * (1+K) * D := by
    rw [mul_add, add_mul, mul_one, hD]
    congr 1
    unfold K
    calc
      H = (D * Q) * H * (Q * D) := by rw [hDQ,hQD,one_mul,mul_one]
      _ = D * (Q * H * Q) * D := by simp only [Matrix.mul_assoc]
  have hdD : D.det ≠ 0 := by
    dsimp only [D]
    rw [det_diagonal,Finset.prod_ne_zero_iff]
    exact fun i _ => by exact_mod_cast (Real.sqrt_pos.2 (hpos i)).ne'
  have hdK : (1+K).det ≠ 0 := by
    have hp : (1+K).PosDef := PosDef.one.add_posSemidef hK
    rw [hp.isHermitian.det_eq_prod_eigenvalues, Finset.prod_ne_zero_iff]
    intro i hi
    intro hi0
    apply (hp.eigenvalues_pos i).ne'
    exact congrArg Complex.re hi0
  change 0 ≤ Real.log ‖(X + H).det‖ - Real.log ‖X.det‖ ∧
    Real.log ‖(X + H).det‖ - Real.log ‖X.det‖ ≤ c⁻¹ * H.trace.re
  have hlog : Real.log ‖(X+H).det‖ - Real.log ‖X.det‖ = Real.log ‖(1+K).det‖ := by
    rw [hfac, ← hD, det_mul, det_mul, det_mul, norm_mul, norm_mul, norm_mul]
    rw [Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hdD) (norm_ne_zero_iff.mpr hdK))
       (norm_ne_zero_iff.mpr hdD), Real.log_mul (norm_ne_zero_iff.mpr hdD)
       (norm_ne_zero_iff.mpr hdK), Real.log_mul (norm_ne_zero_iff.mpr hdD) (norm_ne_zero_iff.mpr hdD)]
    ring
  have htr : K.trace.re ≤ c⁻¹ * H.trace.re := by
    unfold Matrix.trace
    rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hKii : K i i = ((e i)⁻¹ : ℝ) * H i i := by
      dsimp [K,Q]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hsq : ((Real.sqrt (e i))⁻¹)^2 = (e i)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (hpos i).le]
      convert congrArg (fun a : ℝ => (a : ℂ) * H i i) hsq using 1
      push_cast
      ring
    change (K i i).re ≤ _
    rw [hKii, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (he i)) (diag_re_nonneg hH i)
  rw [hlog]
  exact ⟨(logDet_one_add_bounds hK).1,(logDet_one_add_bounds hK).2.trans htr⟩


/-- Finite Hermitian log-determinant tail estimate, with the dependence on the
truncated Gram's lower spectral bound explicit. -/
theorem logDet_add_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X H : Matrix ι ι ℂ) (hx : X.IsHermitian) (hh : H.PosSemidef)
    (c : ℝ) (hc : 0 < c) (hlow : ∀ i, c ≤ hx.eigenvalues i) :
    0 ≤ Real.log ‖(X+H).det‖ - Real.log ‖X.det‖ ∧
    Real.log ‖(X+H).det‖ - Real.log ‖X.det‖ ≤ c⁻¹ * H.trace.re := by
  let U : Matrix ι ι ℂ := hx.eigenvectorUnitary
  let V : Matrix ι ι ℂ := star U
  have huv : U * V = 1 := unitary.coe_mul_star_self hx.eigenvectorUnitary
  have hvu : V * U = 1 := unitary.coe_star_mul_self hx.eigenvectorUnitary
  let Y := V * H * U
  let E : Matrix ι ι ℂ := diagonal fun i => (hx.eigenvalues i : ℂ)
  have hy : Y.PosSemidef := hh.conjTranspose_mul_mul_same U
  have hex : X = U * E * V := hx.spectral_theorem
  have heh : H = U * Y * V := by
    unfold Y
    calc
      H = (U*V)*H*(U*V) := by rw [huv,one_mul,mul_one]
      _ = U * (V * H * U) * V := by simp only [Matrix.mul_assoc]
  have hfull : X+H = U*(E+Y)*V := by rw [mul_add,add_mul,← hex,← heh]
  have hd (A : Matrix ι ι ℂ) : (U*A*V).det = A.det := by
    rw [det_mul,det_mul,mul_right_comm,←det_mul,huv,det_one,one_mul]
  have ht : Y.trace = H.trace := by
    dsimp only [Y]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, huv, one_mul]
  have h1 : (X+H).det = (E+Y).det := congrArg Matrix.det hfull |>.trans (hd _)
  have h2 : X.det = E.det := congrArg Matrix.det hex |>.trans (hd _)
  rw [h1,h2,← ht]
  exact logDet_diagonal_add_bounds hx.eigenvalues Y hy c hc hlow

#print axioms logDet_eq_sum_log
#print axioms logDet_one_add_bounds
#print axioms logDet_diagonal_add_bounds
#print axioms logDet_add_bounds
end GinibreWall
