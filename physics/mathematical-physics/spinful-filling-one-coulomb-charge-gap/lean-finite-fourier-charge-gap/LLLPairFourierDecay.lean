import LLLPairEnvelope

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace
namespace LLLCharge
noncomputable section

def pairBound (k N : ℕ) (x : ℝ) :=
  (4*((N:ℝ)+1))^k * (oscEnvelopeConstant N)^2 *
    Real.exp (-(2*oscEnvelopeRate N)*x^2)

def pairIntegralBound (k N : ℕ) :=
  (4*((N:ℝ)+1))^k * (oscEnvelopeConstant N)^2 *
    Real.sqrt (Real.pi/(2*oscEnvelopeRate N))

theorem pairBound_integrable (k N : ℕ) : Integrable (pairBound k N) := by
  exact (integrable_exp_neg_mul_sq (show 0 < 2*oscEnvelopeRate N by
    unfold oscEnvelopeRate; positivity)).const_mul _

theorem pair_derivative_norm_bound {k j l N : ℕ} (hj : j+k≤N) (hl : l+k≤N) (x : ℝ) :
    ‖iteratedDeriv k (pairFn j l) x‖ ≤ pairBound k N x := by
  rw [pair_iteratedDeriv,Complex.norm_real,Real.norm_eq_abs]
  have H := pair_derivative_gaussian_bound k j l N hj hl x
  unfold pairBound
  simp only [mul_pow,← Real.exp_nat_mul] at H ⊢
  have E : ((2:ℕ):ℝ)*(-oscEnvelopeRate N*x^2) = -(2*oscEnvelopeRate N)*x^2 := by push_cast; ring
  rw [E] at H
  simpa [mul_assoc] using H

theorem pair_deriv_integrable (k j l : ℕ) :
    Integrable (iteratedDeriv k (pairFn j l)) := by
  apply (pairBound_integrable k (j+l+k)).mono'
  · rw [pair_iteratedDeriv]
    exact (continuous_iff_continuousAt.mpr fun x =>
      (pairDeriv_hasDerivAt k j l x).ofReal_comp.continuousAt).aestronglyMeasurable
  · filter_upwards with x
    exact pair_derivative_norm_bound (by omega) (by omega) x

theorem pair_deriv_l1 {k j l N : ℕ} (hj : j+k≤N) (hl : l+k≤N) :
    (∫ x : ℝ, ‖iteratedDeriv k (pairFn j l) x‖) ≤ pairIntegralBound k N := by
  have H := integral_mono (pair_deriv_integrable k j l).norm (pairBound_integrable k N)
    (pair_derivative_norm_bound hj hl)
  unfold pairBound at H
  rwa [integral_const_mul,integral_gaussian] at H

/-- Exact uniformly controlled Fourier tail for the actual Hermite
product, suitable for Poisson at all frequencies in a principal grid. -/
theorem actual_pair_fourier_decay {k j l N : ℕ} (hj : j+k≤N) (hl : l+k≤N) (u : ℝ) :
    (2*Real.pi*|u|)^k * ‖𝓕 (pairFn j l) u‖ ≤ pairIntegralBound k N := by
  have F := congrFun (Real.fourierIntegral_iteratedDeriv (n := k)
    (pair_contDiff j l k) (fun t _ => pair_deriv_integrable t j l) (by simp)) u
  have H := VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ)
    (iteratedDeriv k (pairFn j l)) u
  change ‖𝓕 (iteratedDeriv k (pairFn j l)) u‖ ≤ _ at H
  rw [F,norm_smul,norm_pow] at H
  have E : ‖2*(Real.pi : ℂ)*Complex.I*(u : ℂ)‖ = 2*Real.pi*|u| := by
    simp only [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [E] at H
  exact H.trans (pair_deriv_l1 hj hl)

#print axioms actual_pair_fourier_decay
end
end LLLCharge
