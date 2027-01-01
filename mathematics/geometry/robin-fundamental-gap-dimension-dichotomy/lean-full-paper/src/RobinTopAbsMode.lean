import RobinTopMode
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace X]
set_option maxHeartbeats 1000000

theorem generic_top_abs_mode (m : Measure X) (J : H→L[ℝ]Lp ℝ 2 m) {μ : ℝ} (hμ : 0<μ)
    (hMax : ∀ x : H,‖J x‖^2≤μ*‖x‖^2)
    (hAbs : ∀ x : H,∃ y : H, ‖y‖≤‖x‖ ∧ J y=absLp m (J x))
    (x : H) (hx : endoGram J x=μ•x) :
    ∃ y : H, J y=absLp m (J x) ∧ endoGram J y=μ•y := by
  obtain ⟨y,hy,habs⟩ := hAbs x
  have hMx : ‖J x‖^2=μ*‖x‖^2 := endo_gram_eigen_mass J hx
  have hMy : ‖J y‖^2=μ*‖x‖^2 := by rw [habs,absLp_norm,hMx]
  have hN : ‖x‖≤‖y‖ := by
    have H := hMax y
    rw [hMy] at H
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_left H hμ)
  have hyEq : ‖y‖=‖x‖ := le_antisymm hy hN
  refine ⟨y,habs,top_mode_of_mass hμ hMax y (by rwa [hyEq])⟩

#print axioms generic_top_abs_mode
end RobinFull
