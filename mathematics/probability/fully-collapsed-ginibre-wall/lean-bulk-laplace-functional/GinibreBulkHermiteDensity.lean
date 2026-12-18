import GinibreBulkFourierUniqueness
import GinibreWall
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Polynomial
open scoped ENNReal FourierTransform BigOperators Polynomial

namespace GinibreWall

noncomputable def bulkGaussian (N x : ℝ) : ℝ := Real.exp (-N*x^2/2)

lemma bulkGaussian_pos (N x : ℝ) : 0 < bulkGaussian N x := Real.exp_pos _

theorem bulkGaussian_exp_memLp (N : ℝ) (hN : 0 < N) (r : ℝ) :
    MemLp (fun x : ℝ => bulkGaussian N x * Real.exp (r * |x|)) 2 volume := by
  have hc : Continuous (fun x : ℝ => bulkGaussian N x * Real.exp (r * |x|)) := by
    unfold bulkGaussian
    fun_prop
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  have hB : Integrable (fun x : ℝ => Real.exp (2*r^2/N) * Real.exp (-(N/2)*x^2)) :=
    (integrable_exp_neg_mul_sq (b := N/2) (by positivity)).const_mul _
  apply Integrable.mono hB (hc.pow 2).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, bulkGaussian, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_left (a := 2 * N) _ (by positivity)
  have hn : 2 * N * (2 * r^2/N) = 4*r^2 := by field_simp [hN.ne'] <;> ring
  rw [mul_add (2 * N) (2 * r^2/N), hn]
  have hs : (N * |x|)^2 = N^2 * x^2 := by rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (N*|x| - 2*r), hs]

theorem bulkGaussian_pow_memLp (N : ℝ) (hN : 0 < N) (k : ℕ) :
    MemLp (fun x : ℝ => bulkGaussian N x * x^k) 2 volume := by
  have hE := (bulkGaussian_exp_memLp N hN 1).const_mul (k.factorial : ℝ)
  have hc : Continuous (fun x : ℝ => bulkGaussian N x * x^k) := by
    unfold bulkGaussian
    fun_prop
  refine hE.mono hc.aestronglyMeasurable ?_
  filter_upwards [] with x
  change ‖bulkGaussian N x * x^k‖ ≤ ‖(k.factorial : ℝ) * (bulkGaussian N x * Real.exp (1 * |x|))‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ((bulkGaussian_pos N x).le : 0 ≤ bulkGaussian N x),
    abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (bulkGaussian_pos N x).le (Real.exp_pos _).le)),
    one_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (bulkGaussian_pos N x).le
  simpa only [mul_comm (Real.exp |x|)] using
    (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k)

theorem bulk_gaussian_polynomial_moments_determine (N : ℝ) (hN : 0 < N)
    (f : ℝ → ℝ) (hf : MemLp f 2 volume)
    (hm : ∀ k : ℕ, ∫ x : ℝ, f x * bulkGaussian N x * x^k = 0) :
    f =ᵐ[volume] 0 := by
  let h : ℝ → ℝ := fun x => f x * bulkGaussian N x
  have hM (k : ℕ) : Integrable (fun x : ℝ => h x * x^k) := by
    simpa only [h, mul_assoc, Pi.mul_apply] using
      hf.integrable_mul (bulkGaussian_pow_memLp N hN k)
  have hI : Integrable h := by simpa using hM 0
  have hFourier : 𝓕 (fun x : ℝ => (h x : ℂ)) = 0 := by
    apply bulk_fourier_vanish_of_moments
    · intro k
      have hp : Integrable (fun x : ℝ => ((h x * x^k : ℝ) : ℂ)) := (hM k).ofReal
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hp
    · intro k
      have hp : (∫ x : ℝ, ((h x * x^k : ℝ) : ℂ)) = 0 := by
        have hh := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure ℝ)) (f := fun x => h x * x^k)
        refine hh.trans ?_
        change ((∫ x : ℝ, h x * x^k : ℝ) : ℂ) = 0
        exact_mod_cast hm k
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hp
    · intro r hr
      have hE := hf.norm.integrable_mul (bulkGaussian_exp_memLp N hN r)
      convert hE using 1
      funext x
      simp [h, norm_mul, Real.norm_eq_abs, abs_of_nonneg ((bulkGaussian_pos N x).le : 0 ≤ bulkGaussian N x),
        mul_assoc]
  filter_upwards [bulk_fourier_real_density_unique h hI hFourier] with x hx
  exact (mul_eq_zero.mp hx).resolve_right (Real.exp_ne_zero _)

#print axioms bulk_gaussian_polynomial_moments_determine

noncomputable def bulkHermPoly (N : ℝ) (k : ℕ) : ℝ[X] :=
  C ((sN N)⁻¹ ^ k) * (herm k).comp (C (sN N) * X)

lemma bulkHermPoly_eval (N : ℝ) (k : ℕ) (x : ℝ) :
    (bulkHermPoly N k).eval x = pN N k x := by
  simp [bulkHermPoly, pN, eval_comp]

lemma bulkHermPoly_deg_monic (N : ℝ) (hN : 0 < N) (k : ℕ) :
    (bulkHermPoly N k).natDegree = k ∧ (bulkHermPoly N k).Monic := by
  have hs : sN N ≠ 0 := (Real.sqrt_pos.2 (show 0 < 2*N by positivity)).ne'
  have hi : (sN N)⁻¹ ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero hs)
  have ha : (C (sN N) * X).natDegree = 1 := natDegree_C_mul_X _ hs
  unfold bulkHermPoly
  constructor
  · rw [natDegree_C_mul hi, natDegree_comp, ha, (herm_deg_monic k).1, mul_one]
  · unfold Monic
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (ha ▸ one_ne_zero),
      (herm_deg_monic k).2.leadingCoeff, (herm_deg_monic k).1,
      leadingCoeff_C_mul_X, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hs)]

theorem bulk_actual_real_hermite_complete (N : ℝ) (hN : 0 < N)
    (f : ℝ → ℝ) (hf : MemLp f 2 volume)
    (horth : ∀ k : ℕ, ∫ x : ℝ, f x * bulkGaussian N x * pN N k x = 0) :
    f =ᵐ[volume] 0 := by
  apply bulk_gaussian_polynomial_moments_determine N hN f hf
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let P := bulkHermPoly N k
    have hd : P.natDegree = k := (bulkHermPoly_deg_monic N hN k).1
    have hco : P.coeff k = 1 := by
      rw [← hd, coeff_natDegree]
      exact (bulkHermPoly_deg_monic N hN k).2
    have hPx (x : ℝ) :
        pN N k x = (∑ j ∈ Finset.range k, P.coeff j * x^j) + x^k := by
      rw [← bulkHermPoly_eval, eval_eq_sum_range, hd, Finset.sum_range_succ, hco, one_mul]
    have hi (j : ℕ) : Integrable (fun x : ℝ => f x * bulkGaussian N x * x^j) := by
      simpa only [mul_assoc, Pi.mul_apply] using
        hf.integrable_mul (bulkGaussian_pow_memLp N hN j)
    have hx (x : ℝ) : f x * bulkGaussian N x * pN N k x =
        (∑ j ∈ Finset.range k, P.coeff j * (f x * bulkGaussian N x * x^j)) +
        f x * bulkGaussian N x * x^k := by
      rw [hPx, mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hz := horth k
    simp_rw [hx] at hz
    rw [integral_add (integrable_finset_sum _ (fun j _ => (hi j).const_mul _)) (hi k),
      integral_finset_sum _ (fun j _ => (hi j).const_mul _)] at hz
    have hs : (∑ j ∈ Finset.range k, ∫ x : ℝ, P.coeff j * (f x * bulkGaussian N x * x^j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [integral_const_mul, ih j (Finset.mem_range.mp hj), mul_zero]
    rw [hs, zero_add] at hz
    exact hz

#print axioms bulk_actual_real_hermite_complete

end GinibreWall
