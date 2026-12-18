import GinibreBulkHermiteDensity

open MeasureTheory Filter
open scoped ENNReal

namespace GinibreWall

theorem bulkGaussian_hermite_memLp (N : ℝ) (hN : 0 < N) (k : ℕ) :
    MemLp (fun x : ℝ => bulkGaussian N x * pN N k x) 2 volume := by
  let P := bulkHermPoly N k
  have he : ∀ x : ℝ, pN N k x = ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * x^j := by
    intro x
    rw [← bulkHermPoly_eval, Polynomial.eval_eq_sum_range]
  simp_rw [he, Finset.mul_sum]
  apply memLp_finset_sum
  intro j _
  simpa only [mul_left_comm] using (bulkGaussian_pow_memLp N hN j).const_mul (P.coeff j)

theorem bulk_actual_complex_hermite_complete (N : ℝ) (hN : 0 < N)
    (f : ℝ → ℂ) (hf : MemLp f 2 volume)
    (horth : ∀ k : ℕ, ∫ x : ℝ, f x * (bulkGaussian N x * pN N k x : ℝ) = 0) :
    f =ᵐ[volume] 0 := by
  have hmr : MemLp (fun x => (f x).re) 2 volume :=
    hf.continuousLinearMap_comp Complex.reCLM
  have hmi : MemLp (fun x => (f x).im) 2 volume :=
    hf.continuousLinearMap_comp Complex.imCLM
  have hI (k : ℕ) : Integrable (fun x : ℝ => f x * (bulkGaussian N x * pN N k x : ℝ)) := by
    have hM : MemLp (fun x : ℝ => ((bulkGaussian N x * pN N k x : ℝ) : ℂ)) 2 volume :=
      (bulkGaussian_hermite_memLp N hN k).continuousLinearMap_comp Complex.ofRealCLM
    exact hf.integrable_mul hM
  have hR := bulk_actual_real_hermite_complete N hN (fun x => (f x).re) hmr (by
    intro k
    have hh := integral_re (hI k)
    rw [horth k] at hh
    simpa [RCLike.re_eq_complex_re, Complex.mul_re, mul_assoc] using hh)
  have hJ := bulk_actual_real_hermite_complete N hN (fun x => (f x).im) hmi (by
    intro k
    have hh := integral_im (hI k)
    rw [horth k] at hh
    simpa [RCLike.im_eq_complex_im, Complex.mul_im, mul_assoc] using hh)
  filter_upwards [hR, hJ] with x hx hy
  exact Complex.ext hx hy

#print axioms bulk_actual_complex_hermite_complete

end GinibreWall
