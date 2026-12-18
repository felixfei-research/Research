import TFIMQuantumGapFromDecay
import TFIMMatrixGibbsTrace

namespace SignedTFIM

noncomputable def leastField {N : Type*} [Fintype N] [Nonempty N] (B : N → ℝ) : ℝ :=
  (Finset.univ.image B).min' (Finset.univ_nonempty.image B)

noncomputable def interactionWidth {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) : ℝ :=
  (Finset.univ.image hJ.eigenvalues).max' (Finset.univ_nonempty.image _) -
  (Finset.univ.image hJ.eigenvalues).min' (Finset.univ_nonempty.image _)

noncomputable def sharpRate {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (B : N → ℝ) : ℝ :=
  2*Real.sqrt (leastField B*(leastField B-interactionWidth J hJ))

/-- Last bridge to the paper's sharp width-dependent full quantum gap. The
    uniform matrix-Gibbs bound on the short arc is the remaining analytic input. -/
theorem tfim_sharp_quantum_gap_from_matrix_decay {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (h B : N → ℝ) (hB : ∀ i, 0 < B i)
    (_hw : interactionWidth J hJ < leastField B)
    (decay : let ha := tfimMatrix_hermitian J h B
      ∀ i₀, (∀ j, ha.eigenvalues i₀ ≤ ha.eigenvalues j) →
        ∀ γ < sharpRate J hJ B, ∀ f : (N → Bool) → ℝ,
          ∃ C : ℝ, ∀ t ≥ 0, ∀ β ≥ 2*t,
            matrixConnectedGibbs (tfimMatrix J h B) (ha.eigenvalues i₀) f t β ≤ C*Real.exp (-γ*t)) :
    let ha := tfimMatrix_hermitian J h B
    ∃ i₀, ∀ j ≠ i₀, sharpRate J hJ B ≤ ha.eigenvalues j-ha.eigenvalues i₀ := by
  apply tfim_full_gap_from_finite_temperature_decay J h B hB
  dsimp only
  intro i₀ hi₀ γ hγ f
  let ha := tfimMatrix_hermitian J h B
  obtain ⟨C,hC⟩ := decay i₀ hi₀ γ hγ f
  refine ⟨C, fun t ht β hβ => ?_⟩
  rw [← matrixConnectedGibbs_eq_spectral _ ha]
  exact hC t ht β hβ

#print axioms tfim_sharp_quantum_gap_from_matrix_decay
end SignedTFIM
