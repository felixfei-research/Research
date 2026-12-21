import CriticalRange.PittSpectralNormalization
import CriticalRange.ActualAnchoredSLNDInnovation

/-!
# Literal signed isotropic fBM covariance from the spectral integral

The finite coefficients can have arbitrary signs. The common positive
normalizer and factor of one half are determined by the exact ordinary
covariance, not assumed. This does not yet prove the uniform Pitt bound.
-/

open MeasureTheory
open scoped BigOperators

namespace CriticalRange
noncomputable section

/-- The pointwise weighted cross kernel obtained by polarizing the
spectral increments. This kernel can be signed. -/
def pittSpectralPairKernel {N : ℕ} (H : ℝ)
    (s t ξ : PittSpectralSpace N) : ℝ :=
  (pittSpectralCosKernel H s ξ + pittSpectralCosKernel H t ξ -
    pittSpectralCosKernel H (s - t) ξ) / 2

theorem pitt_spectral_pair_integrable {N : ℕ} (hN : 0 < N)
    {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1) (s t : PittSpectralSpace N) :
    Integrable (pittSpectralPairKernel H s t)
      (volume : Measure (PittSpectralSpace N)) := by
  have h := pitt_spectral_cosKernel_integrable hN hH₀ hH₁
  exact (((h s).add (h t)).sub (h (s-t))).div_const (2 : ℝ)

theorem pitt_spectral_pair_integral_eq_covariance {N : ℕ} (hN : 0 < N)
    {H A : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1)
    (hA : ∀ u : PittSpectralSpace N, pittSpectralEnergy H u = A * ‖u‖ ^ (2*H))
    (s t : PittSpectralSpace N) :
    (∫ ξ, pittSpectralPairKernel H s t ξ ∂(volume : Measure (PittSpectralSpace N))) =
      A * isotropicFBMCovariance H s t := by
  have h := pitt_spectral_cosKernel_integrable hN hH₀ hH₁
  change (∫ ξ, (pittSpectralCosKernel H s ξ + pittSpectralCosKernel H t ξ -
    pittSpectralCosKernel H (s-t) ξ)/2 ∂volume) = _
  have hsum : Integrable (fun ξ => pittSpectralCosKernel H s ξ + pittSpectralCosKernel H t ξ)
      (volume : Measure (PittSpectralSpace N)) := (h s).add (h t)
  rw [integral_div, integral_sub (f := fun ξ => pittSpectralCosKernel H s ξ +
    pittSpectralCosKernel H t ξ) hsum (h (s-t)), integral_add (h s) (h t)]
  change (pittSpectralEnergy H s + pittSpectralEnergy H t -
    pittSpectralEnergy H (s-t))/2 = _
  rw [hA s, hA t, hA (s-t), isotropicFBMCovariance]
  ring

/-- Physical weighted residual norm squared before normalization. -/
def pittSpectralResidualEnergyIntegrand {N : ℕ} {J : Type} [Fintype J]
    (H : ℝ) (u : J → PittSpectralSpace N) (a : J → ℝ) (ξ : PittSpectralSpace N) : ℝ :=
  ‖pittSpectralResidual u a ξ‖ ^ 2 * pittSpectralWeight N H ‖ξ‖

theorem pitt_spectral_residual_weighted_polarization {N : ℕ} {J : Type} [Fintype J]
    (H : ℝ) (u : J → PittSpectralSpace N) (a : J → ℝ) (ξ : PittSpectralSpace N) :
    pittSpectralResidualEnergyIntegrand H u a ξ =
      ∑ i, ∑ j, a i * a j * pittSpectralPairKernel H (u i) (u j) ξ := by
  unfold pittSpectralResidualEnergyIntegrand
  rw [pitt_spectral_residual_cosine_polarization]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [pittSpectralPairKernel, pittSpectralCosKernel]
  ring

theorem pitt_spectral_residual_energy_integrable {N : ℕ} (hN : 0 < N)
    {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1) {J : Type} [Fintype J]
    (u : J → PittSpectralSpace N) (a : J → ℝ) :
    Integrable (pittSpectralResidualEnergyIntegrand H u a)
      (volume : Measure (PittSpectralSpace N)) := by
  rw [show pittSpectralResidualEnergyIntegrand H u a =
    (fun ξ => ∑ i, ∑ j, a i * a j * pittSpectralPairKernel H (u i) (u j) ξ) from
    funext (pitt_spectral_residual_weighted_polarization H u a)]
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  exact (pitt_spectral_pair_integrable hN hH₀ hH₁ (u i) (u j)).const_mul (a i * a j)

/-- Exact signed covariance quadratic, normalized simultaneously for
every finite point family and arbitrary real coefficients. -/
theorem pitt_spectral_residual_energy_eq_covariance {N : ℕ} (hN : 0 < N)
    {H A : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1)
    (hA : ∀ u : PittSpectralSpace N, pittSpectralEnergy H u = A * ‖u‖ ^ (2*H))
    {J : Type} [Fintype J] (u : J → PittSpectralSpace N) (a : J → ℝ) :
    (∫ ξ, pittSpectralResidualEnergyIntegrand H u a ξ ∂volume) =
      A * criticalCovarianceQuadratic H u a := by
  let F : J → J → PittSpectralSpace N → ℝ :=
    fun i j ξ => a i * a j * pittSpectralPairKernel H (u i) (u j) ξ
  have hF (i j : J) : Integrable (F i j) (volume : Measure (PittSpectralSpace N)) :=
    (pitt_spectral_pair_integrable hN hH₀ hH₁ (u i) (u j)).const_mul (a i * a j)
  have hsum (i : J) : Integrable (fun ξ => ∑ j, F i j ξ)
      (volume : Measure (PittSpectralSpace N)) :=
    integrable_finset_sum Finset.univ (fun j _ => hF i j)
  calc
    (∫ ξ, pittSpectralResidualEnergyIntegrand H u a ξ ∂volume) =
        ∫ ξ, ∑ i, ∑ j, F i j ξ ∂volume := by
      exact integral_congr_ae (Filter.Eventually.of_forall
        (pitt_spectral_residual_weighted_polarization H u a))
    _ = ∑ i, ∑ j, ∫ ξ, F i j ξ ∂volume := by
      rw [integral_finset_sum Finset.univ (fun i _ => hsum i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact integral_finset_sum Finset.univ (fun j _ => hF i j)
    _ = A * criticalCovarianceQuadratic H u a := by
      rw [criticalCovarianceQuadratic, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      change (∫ ξ, (a i * a j) * pittSpectralPairKernel H (u i) (u j) ξ ∂volume) = _
      rw [integral_const_mul, pitt_spectral_pair_integral_eq_covariance hN hH₀ hH₁ hA]
      ring

theorem pitt_finite_signed_quadratic_has_spectral_density {N : ℕ} (hN : 0 < N)
    {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ {J : Type} [Fintype J]
      (u : J → PittSpectralSpace N) (a : J → ℝ),
      (∫ ξ, pittSpectralResidualEnergyIntegrand H u a ξ ∂volume) =
        A * criticalCovarianceQuadratic H u a := by
  obtain ⟨A, hA, hEq⟩ := pitt_spectral_energy_normalizer hN hH₀ hH₁
  exact ⟨A, hA, fun u a => pitt_spectral_residual_energy_eq_covariance hN hH₀ hH₁ hEq u a⟩

end
end CriticalRange
