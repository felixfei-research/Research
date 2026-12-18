import TFIMGroundSupport
import TFIMGibbsSpectralLimit

namespace SignedTFIM
open Filter

/-- Exact TFIM finite-dimensional quantum spectral step. The covariance bound is the
    analytic input; neither positivity of the ground vector nor simplicity is assumed. -/
theorem tfim_full_gap_from_all_observable_decay {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) (hB : ∀ i, 0 < B i) (Γ : ℝ)
    (decay : let ha := tfimMatrix_hermitian J h B
      ∀ i₀, (∀ j, ha.eigenvalues i₀ ≤ ha.eigenvalues j) →
        ∀ γ < Γ, ∀ (f : (N → Bool) → ℝ), ∃ C : ℝ, ∀ t ≥ 0,
          diagonalSpectralCov ha.eigenvectorBasis i₀ ha.eigenvalues f t ≤
            C*Real.exp (-γ*t)) :
    let ha := tfimMatrix_hermitian J h B
    ∃ i₀, (∀ x, ha.eigenvectorBasis i₀ x ≠ 0) ∧
      (∀ j ≠ i₀, ha.eigenvalues i₀ < ha.eigenvalues j ∧
        Γ ≤ ha.eigenvalues j-ha.eigenvalues i₀) := by
  classical
  let ha := tfimMatrix_hermitian J h B
  obtain ⟨i₀,hs,hmin⟩ := tfim_unique_lowest_full_support J h B hB
  have hmin' (j : N → Bool) : ha.eigenvalues i₀ ≤ ha.eigenvalues j := by
    by_cases hj : j=i₀
    · rw [hj]
    · exact (hmin j hj).le
  refine ⟨i₀,hs,fun j hj => ⟨hmin j hj,?_⟩⟩
  by_contra hn
  let γ := (Γ+(ha.eigenvalues j-ha.eigenvalues i₀))/2
  have hg : γ < Γ := by dsimp [γ]; linarith
  have H := full_gap_of_diagonal_decay ha.eigenvectorBasis i₀ ha.eigenvalues hs γ
    (decay i₀ hmin' γ hg) j hj
  dsimp [γ] at H
  linarith


/-- The paper's zero-temperature passage, starting from a uniform finite-temperature
    bound in the exact spectral Gibbs expression. -/
theorem tfim_full_gap_from_finite_temperature_decay {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) (hB : ∀ i, 0 < B i) (Γ : ℝ)
    (decay : let ha := tfimMatrix_hermitian J h B
      ∀ i₀, (∀ j, ha.eigenvalues i₀ ≤ ha.eigenvalues j) →
        ∀ γ < Γ, ∀ (f : (N → Bool) → ℝ), ∃ C : ℝ, ∀ t ≥ 0, ∀ β ≥ 2*t,
          gibbsSpectralDiagonalCov ha.eigenvectorBasis i₀ ha.eigenvalues f t β ≤
            C*Real.exp (-γ*t)) :
    let ha := tfimMatrix_hermitian J h B
    ∃ i₀, ∀ j ≠ i₀, Γ ≤ ha.eigenvalues j-ha.eigenvalues i₀ := by
  classical
  let ha := tfimMatrix_hermitian J h B
  obtain ⟨k,hk,hkmin⟩ := tfim_unique_lowest_full_support J h B hB
  have H := tfim_full_gap_from_all_observable_decay J h B hB Γ (by
    dsimp only
    intro i₀ hi₀ γ hγ f
    obtain ⟨C,hC⟩ := decay i₀ hi₀ γ hγ f
    have eik : i₀=k := by
      by_contra hn
      exact (not_lt_of_ge (hi₀ k)) (hkmin i₀ hn)
    subst i₀
    refine ⟨C,fun t ht => ?_⟩
    exact le_of_tendsto (gibbsSpectralDiagonalCov_limit ha.eigenvectorBasis k ha.eigenvalues hkmin f t)
      (eventually_atTop.2 ⟨2*t,fun β hβ => hC t ht β hβ⟩))
  obtain ⟨i,hi,hgap⟩ := H
  exact ⟨i,fun j hj => (hgap j hj).2⟩

#print axioms tfim_full_gap_from_all_observable_decay
#print axioms tfim_full_gap_from_finite_temperature_decay
end SignedTFIM
