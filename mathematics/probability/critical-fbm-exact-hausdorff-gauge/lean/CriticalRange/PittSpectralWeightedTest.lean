import CriticalRange.PittSpectralFixedBump
import CriticalRange.PittSpectralSignedCovariance

/-!
# Fourier test extraction and the scale-one weighted finite estimate

The target survives the actual Fourier integral. Every competitor,
including the origin term, is killed by the already constructed bump.
The weighted estimate uses a pointwise square with no probabilistic or
finished Pitt hypothesis.
-/

open MeasureTheory
open scoped BigOperators

namespace CriticalRange
noncomputable section

private theorem pitt_spectral_phase_neg_mul {N : ℕ} (u v ξ : PittSpectralSpace N) :
    pittSpectralPhase (-v) ξ * pittSpectralPhase u ξ = pittSpectralPhase (u-v) ξ := by
  have hneg : pittSpectralAngle (-v) ξ = -pittSpectralAngle v ξ := by
    simp [pittSpectralAngle, inner_neg_left]
  have h : pittSpectralAngle (-v) ξ + pittSpectralAngle u ξ =
      pittSpectralAngle (u-v) ξ := by
    rw [hneg, pitt_spectral_angle_sub_left]
    ring
  unfold pittSpectralPhase
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, h]

def pittSpectralModulatedTest {N : ℕ} {J : Type} [Fintype J]
    (u : J → PittSpectralSpace N) (k : J) (a : J → ℝ) (ξ : PittSpectralSpace N) : ℂ :=
  pittSpectralPhase (-u k) ξ * pittSpectralResidual u a ξ * pittSpectralBumpFourier N ξ

private def pittSpectralModulatedTerm {N : ℕ} {J : Type} [Fintype J]
    (u : J → PittSpectralSpace N) (k : J) (a : J → ℝ) (j : J) (ξ : PittSpectralSpace N) : ℂ :=
  (a j : ℂ) * (pittSpectralPhase (u j-u k) ξ * pittSpectralBumpFourier N ξ -
    pittSpectralPhase (-u k) ξ * pittSpectralBumpFourier N ξ)

private theorem pitt_spectral_modulated_pointwise {N : ℕ} {J : Type} [Fintype J]
    (u : J → PittSpectralSpace N) (k : J) (a : J → ℝ) (ξ : PittSpectralSpace N) :
    pittSpectralModulatedTest u k a ξ = ∑ j, pittSpectralModulatedTerm u k a j ξ := by
  unfold pittSpectralModulatedTest pittSpectralResidual
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  calc
    _ = (a j : ℂ) * ((pittSpectralPhase (-u k) ξ * pittSpectralPhase (u j) ξ) *
        pittSpectralBumpFourier N ξ - pittSpectralPhase (-u k) ξ * pittSpectralBumpFourier N ξ) := by
      ring
    _ = _ := by rw [pitt_spectral_phase_neg_mul, pittSpectralModulatedTerm]

private theorem pitt_spectral_modulated_term_integrable {N : ℕ} {J : Type} [Fintype J]
    (u : J → PittSpectralSpace N) (k : J) (a : J → ℝ) (j : J) :
    Integrable (pittSpectralModulatedTerm u k a j)
      (volume : Measure (PittSpectralSpace N)) :=
  ((pitt_spectral_phase_mul_bumpFourier_integrable (u j-u k)).sub
    (pitt_spectral_phase_mul_bumpFourier_integrable (-u k))).const_mul (a j : ℂ)

theorem pitt_spectral_modulated_test_integrable {N : ℕ} {J : Type} [Fintype J]
    (u : J → PittSpectralSpace N) (k : J) (a : J → ℝ) :
    Integrable (pittSpectralModulatedTest u k a) (volume : Measure (PittSpectralSpace N)) := by
  rw [show pittSpectralModulatedTest u k a =
    (fun ξ => ∑ j, pittSpectralModulatedTerm u k a j ξ) from
      funext (pitt_spectral_modulated_pointwise u k a)]
  exact integrable_finset_sum Finset.univ
    (fun j _ => pitt_spectral_modulated_term_integrable u k a j)

theorem pitt_spectral_modulated_test_integral_one {N : ℕ} {J : Type} [Fintype J]
    (u : J → PittSpectralSpace N) (k : J) (a : J → ℝ)
    (ha : a k = 1) (hOrigin : 1 ≤ ‖u k‖) (hSep : ∀ j, j ≠ k → 1 ≤ ‖u j-u k‖) :
    (∫ ξ, pittSpectralModulatedTest u k a ξ ∂volume) = 1 := by
  classical
  have hz : pittSpectralBump N (-u k) = 0 :=
    pitt_spectral_bump_vanishes (-u k) (by simpa using hOrigin)
  calc
    (∫ ξ, pittSpectralModulatedTest u k a ξ ∂volume) =
        ∫ ξ, ∑ j, pittSpectralModulatedTerm u k a j ξ ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall (pitt_spectral_modulated_pointwise u k a))
    _ = ∑ j, ∫ ξ, pittSpectralModulatedTerm u k a j ξ ∂volume :=
      integral_finset_sum Finset.univ (fun j _ => pitt_spectral_modulated_term_integrable u k a j)
    _ = ∑ j, (a j : ℂ) * pittSpectralBump N (u j-u k) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      unfold pittSpectralModulatedTerm
      rw [integral_const_mul,
        integral_sub (pitt_spectral_phase_mul_bumpFourier_integrable (u j-u k))
          (pitt_spectral_phase_mul_bumpFourier_integrable (-u k)),
        pitt_spectral_bump_inverse_fourier, pitt_spectral_bump_inverse_fourier, hz, sub_zero]
    _ = 1 := by
      rw [Finset.sum_eq_single k]
      · rw [ha, sub_self, pitt_spectral_bump_zero, Complex.ofReal_one, one_mul]
      · intro j _ hj
        rw [pitt_spectral_bump_vanishes (u j-u k) (hSep j hj), mul_zero]
      · intro h
        exact (h (Finset.mem_univ k)).elim

private theorem pitt_spectral_reciprocal_weight {N : ℕ} (H : ℝ)
    (ξ : PittSpectralSpace N) (hξ : ξ ≠ 0) :
    pittSpectralWeight N H ‖ξ‖ * ‖ξ‖ ^ ((N : ℝ) + 2*H) = 1 := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have he : -(N:ℝ)-2*H = -((N:ℝ)+2*H) := by ring
  unfold pittSpectralWeight
  rw [he, Real.rpow_neg (norm_nonneg ξ)]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne'

private theorem pitt_spectral_weighted_test_pointwise {N : ℕ} {J : Type} [Fintype J]
    (H : ℝ) (u : J → PittSpectralSpace N) (k : J) (a : J → ℝ)
    {C : ℝ} (hC : 0 < C) (ξ : PittSpectralSpace N) :
    2 * ‖pittSpectralModulatedTest u k a ξ‖ ≤
      C * pittSpectralResidualEnergyIntegrand H u a ξ +
        pittSpectralTestDualIntegrand N H ξ / C := by
  by_cases hx : ξ = 0
  · subst ξ
    have hr : pittSpectralResidual u a 0 = 0 := by
      simp [pittSpectralResidual, pittSpectralPhase, pittSpectralAngle]
    have hp := pitt_spectral_testDual_nonneg N H (0 : PittSpectralSpace N)
    simp only [pittSpectralModulatedTest, pittSpectralResidualEnergyIntegrand,
      hr, mul_zero, zero_mul, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_add]
    exact div_nonneg hp hC.le
  · let W := pittSpectralWeight N H ‖ξ‖
    let Y := ‖ξ‖ ^ ((N:ℝ)+2*H)
    let R := ‖pittSpectralResidual u a ξ‖
    let B := ‖pittSpectralBumpFourier N ξ‖
    have hW : 0 < W := pitt_spectral_weight_pos N H (norm_pos_iff.2 hx)
    have hWY : W * Y = 1 := pitt_spectral_reciprocal_weight H ξ hx
    unfold pittSpectralModulatedTest
    rw [norm_mul, norm_mul, pitt_spectral_phase_norm, one_mul]
    change 2 * (R * B) ≤ C * (R^2 * W) + B^2 * Y / C
    apply (mul_le_mul_iff_left₀ (mul_pos hC hW)).1
    calc
      2 * (R * B) * (C * W) = 2 * (C * W * R) * B := by ring
      _ ≤ (C * W * R)^2 + B^2 := by nlinarith only [sq_nonneg (C * W * R-B)]
      _ = (C * (R^2 * W)) * (C*W) + B^2 := by ring
      _ = (C * (R^2 * W)) * (C*W) + (B^2 / C * C) * (W * Y) := by
        rw [div_mul_cancel₀ _ hC.ne', hWY, mul_one]
      _ = (C * (R^2 * W) + B^2 * Y / C) * (C * W) := by ring

def pittSpectralTestDualMass (N : ℕ) (H : ℝ) : ℝ :=
  ∫ ξ, pittSpectralTestDualIntegrand N H ξ ∂volume

theorem pitt_spectral_testDualMass_nonneg (N : ℕ) (H : ℝ) :
    0 ≤ pittSpectralTestDualMass N H :=
  integral_nonneg (pitt_spectral_testDual_nonneg N H)

/-- The normalized weighted residual energy is uniformly positive at
separation one. D+1 avoids any division by a possibly zero test mass. -/
theorem pitt_spectral_residual_energy_unit_lower {N : ℕ} (hN : 0 < N)
    {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1)
    {J : Type} [Fintype J] (u : J → PittSpectralSpace N) (k : J) (a : J → ℝ)
    (ha : a k = 1) (hOrigin : 1 ≤ ‖u k‖) (hSep : ∀ j, j ≠ k → 1 ≤ ‖u j-u k‖) :
    1 ≤ (1 + pittSpectralTestDualMass N H) *
      (∫ ξ, pittSpectralResidualEnergyIntegrand H u a ξ ∂volume) := by
  let C := 1 + pittSpectralTestDualMass N H
  have hD := pitt_spectral_testDualMass_nonneg N H
  have hC : 0 < C := by dsimp [C]; linarith
  have hdiv : pittSpectralTestDualMass N H / C < 1 := by
    apply (div_lt_iff₀ hC).2
    dsimp [C]
    linarith
  have ht := pitt_spectral_modulated_test_integrable u k a
  have hr := pitt_spectral_residual_energy_integrable hN hH₀ hH₁ u a
  have hd := pitt_spectral_testDual_integrable N hH₀ hH₁
  have hl : 2 ≤ ∫ ξ, 2 * ‖pittSpectralModulatedTest u k a ξ‖ ∂volume := by
    rw [integral_const_mul]
    have hn := norm_integral_le_integral_norm (pittSpectralModulatedTest u k a)
      (μ := (volume : Measure (PittSpectralSpace N)))
    rw [pitt_spectral_modulated_test_integral_one u k a ha hOrigin hSep, norm_one] at hn
    linarith
  have hh := integral_mono (ht.norm.const_mul (2 : ℝ)) ((hr.const_mul C).add (hd.div_const C))
    (pitt_spectral_weighted_test_pointwise H u k a hC)
  change (∫ ξ, 2 * ‖pittSpectralModulatedTest u k a ξ‖ ∂volume) ≤
    (∫ ξ, C * pittSpectralResidualEnergyIntegrand H u a ξ +
      pittSpectralTestDualIntegrand N H ξ / C ∂volume) at hh
  rw [integral_add (hr.const_mul C) (hd.div_const C),
    integral_const_mul C (pittSpectralResidualEnergyIntegrand H u a),
    integral_div C (pittSpectralTestDualIntegrand N H)] at hh
  change (∫ ξ, 2 * ‖pittSpectralModulatedTest u k a ξ‖ ∂volume) ≤
    C * (∫ ξ, pittSpectralResidualEnergyIntegrand H u a ξ ∂volume) +
      pittSpectralTestDualMass N H / C at hh
  change 1 ≤ C * (∫ ξ, pittSpectralResidualEnergyIntegrand H u a ξ ∂volume)
  linarith [hl.trans hh]

end
end CriticalRange
