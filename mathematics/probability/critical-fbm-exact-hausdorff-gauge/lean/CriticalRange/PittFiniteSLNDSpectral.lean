import CriticalRange.PittSpectralWeightedTest

/-!
# The literal finite scalar Pitt input via the Euclidean spectral test

This closes the paper-level argument against exactly the residual
predicate consumed by the critical fBM stack. The source is an isolated
candidate pending compiler and independent audit. It does not discharge
the separate HLY covering bound.
-/

open MeasureTheory
open scoped BigOperators

namespace CriticalRange
noncomputable section

private theorem pitt_spectral_iso_covariance_smul_pos {N : ℕ} (H : ℝ)
    {r : ℝ} (hr : 0 < r) (s t : PittSpectralSpace N) :
    isotropicFBMCovariance H (r • s) (r • t) =
      r ^ (2*H) * isotropicFBMCovariance H s t := by
  have hnorm (x : PittSpectralSpace N) : ‖r • x‖ ^ (2*H) = r ^ (2*H) * ‖x‖ ^ (2*H) := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg x)]
  unfold isotropicFBMCovariance
  rw [← smul_sub r s t, hnorm s, hnorm t, hnorm (s-t)]
  ring

private theorem pitt_spectral_quadratic_smul_pos {N : ℕ} (H : ℝ)
    {r : ℝ} (hr : 0 < r) {J : Type} [Fintype J]
    (u : J → PittSpectralSpace N) (a : J → ℝ) :
    criticalCovarianceQuadratic H (fun j => r • u j) a =
      r ^ (2*H) * criticalCovarianceQuadratic H u a := by
  unfold criticalCovarianceQuadratic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pitt_spectral_iso_covariance_smul_pos H hr]
  ring

theorem pitt_finite_scalar_slnd_euclidean_from_spectral {N : ℕ} (hN : 0 < N)
    {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1) :
    ∃ σ : ℝ, 0 < σ ∧ PittFiniteScalarSLND (PittSpectralSpace N) H σ := by
  obtain ⟨A, hA, hspec⟩ := pitt_finite_signed_quadratic_has_spectral_density hN hH₀ hH₁
  let C := 1 + pittSpectralTestDualMass N H
  have hD := pitt_spectral_testDualMass_nonneg N H
  have hC : 0 < C := by dsimp [C]; linarith
  have hAC : 0 < A*C := mul_pos hA hC
  refine ⟨(A*C)⁻¹, inv_pos.mpr hAC, ?_⟩
  intro J inst u k a δ hak hδ h0 hsep
  by_cases hδ0 : δ = 0
  · subst δ
    have hexp : (2*H : ℝ) ≠ 0 := (mul_pos (by norm_num) hH₀).ne'
    rw [Real.zero_rpow hexp, mul_zero]
    have hE : 0 ≤ ∫ ξ, pittSpectralResidualEnergyIntegrand H u a ξ ∂volume :=
      integral_nonneg (fun ξ => mul_nonneg (sq_nonneg _)
        (pitt_spectral_weight_nonneg N H (norm_nonneg ξ)))
    rw [hspec u a] at hE
    exact nonneg_of_mul_nonneg_right hE hA
  · have hδp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    let v : J → PittSpectralSpace N := fun j => δ⁻¹ • u j
    have hnorm (x : PittSpectralSpace N) (hx : δ ≤ ‖x‖) : 1 ≤ ‖δ⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ)]
      calc
        1 = δ⁻¹ * δ := (inv_mul_cancel₀ hδ0).symm
        _ ≤ δ⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hδ)
    have hv0 : 1 ≤ ‖v k‖ := hnorm (u k) h0
    have hvsep (j : J) (hj : j ≠ k) : 1 ≤ ‖v j-v k‖ := by
      change 1 ≤ ‖δ⁻¹ • u j-δ⁻¹ • u k‖
      rw [← smul_sub]
      have hji : δ ≤ ‖u j-u k‖ := by
        rw [norm_sub_rev (u j) (u k)]
        exact hsep j hj
      exact hnorm (u j-u k) hji
    have htest := pitt_spectral_residual_energy_unit_lower hN hH₀ hH₁ v k a hak hv0 hvsep
    change 1 ≤ C * (∫ ξ, pittSpectralResidualEnergyIntegrand H v a ξ ∂volume) at htest
    rw [hspec v a] at htest
    have hscale : criticalCovarianceQuadratic H v a =
        (δ⁻¹) ^ (2*H) * criticalCovarianceQuadratic H u a :=
      pitt_spectral_quadratic_smul_pos H (inv_pos.mpr hδp) u a
    rw [hscale, Real.inv_rpow hδ] at htest
    have hp : 0 < δ ^ (2*H) := Real.rpow_pos_of_pos hδp _
    have htest' : 1 ≤ (criticalCovarianceQuadratic H u a * (A*C)) / δ ^ (2*H) :=
      htest.trans_eq (by rw [div_eq_mul_inv]; ring)
    have hl : δ ^ (2*H) ≤ criticalCovarianceQuadratic H u a * (A*C) := by
      simpa only [one_mul] using (le_div_iff₀ hp).1 htest'
    calc
      (A*C)⁻¹ * δ ^ (2*H) = δ ^ (2*H) / (A*C) := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ criticalCovarianceQuadratic H u a := (div_le_iff₀ hAC).2 hl

end
end CriticalRange
