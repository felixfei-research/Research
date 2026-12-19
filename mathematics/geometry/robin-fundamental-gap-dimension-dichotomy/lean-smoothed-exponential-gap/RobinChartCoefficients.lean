import RobinWeightedTransfer
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology

noncomputable section
namespace RobinSmoothing

variable {X H E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Strong convergence of actual chart multiplication on a fixed square
integrable vector field, under bounded pointwise matrix coefficients.
The norm formula is the fixed-chart L² realization, not convergence. -/
theorem matrix_multiplier_strong (μ : Measure X)
    (A : ℕ → X → E →L[ℝ] F) (A₀ : X → E →L[ℝ] F)
    (w : X → E) (v : ℕ → H) (v₀ : H) (C : ℝ) (hC : 0≤C)
    (hsq : Integrable (fun x => ‖w x‖^2) μ)
    (bound : ∀ᵐ x ∂μ, (∀ n, ‖A n x‖≤C) ∧ ‖A₀ x‖≤C)
    (point : ∀ᵐ x ∂μ, Tendsto (fun n => (A n x) (w x)) atTop (𝓝 ((A₀ x) (w x))))
    (hmeas : ∀ n, AEStronglyMeasurable (fun x => ‖(A n x) (w x)-(A₀ x) (w x)‖^2) μ)
    (realization : ∀ n, ‖v n-v₀‖^2=∫ x, ‖(A n x) (w x)-(A₀ x) (w x)‖^2 ∂μ) :
    Tendsto v atTop (𝓝 v₀) := by
  let g := fun n x => ‖(A n x) (w x)-(A₀ x) (w x)‖^2
  have hlim (x : X) (hx : Tendsto (fun n => (A n x) (w x)) atTop (𝓝 ((A₀ x) (w x)))) :
      Tendsto (fun n => g n x) atTop (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp hx).pow 2
    simpa [g] using h
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖g n x‖≤(2*C)^2*‖w x‖^2 := by
    apply Eventually.of_forall
    intro n
    filter_upwards [bound] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0≤g n x from sq_nonneg _)]
    have hdiff : ‖A n x (w x)-A₀ x (w x)‖≤(2*C)*‖w x‖ := by
      apply (norm_sub_le _ _).trans
      have h1 := ((A n x).le_opNorm (w x)).trans (mul_le_mul_of_nonneg_right (hx.1 n) (norm_nonneg _))
      have h2 := ((A₀ x).le_opNorm (w x)).trans (mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _))
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hdiff _).trans_eq (by ring)
  have hE := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hmeas)
    hbound (hsq.const_mul ((2*C)^2)) (point.mono hlim)
  simp only [integral_zero] at hE
  have ht : Tendsto (fun n => ‖v n-v₀‖^2) atTop (𝓝 0) := by
    apply hE.congr
    intro n
    exact (realization n).symm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hfun : (Real.sqrt ∘ fun n => ‖v n-v₀‖^2) = fun n => ‖v n-v₀‖ :=
    funext (fun n => Real.sqrt_sq (norm_nonneg _))
  simpa only [hfun, Real.sqrt_zero] using hs

#print axioms matrix_multiplier_strong


section Actual

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- L² coefficient data on the common fixed chart. The input cases are
mass density, transformed gradient and boundary-trace blocks, and their
transpose blocks. -/
structure MatrixMultiplierReadout (X E F : Type*) [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℕ → P →L[ℝ] Q) (B₀ : P →L[ℝ] Q) where
  measure : Measure X
  coefficient : ℕ → X → E →L[ℝ] F
  coefficient₀ : X → E →L[ℝ] F
  represent : P → X → E
  size : ℝ
  size_nonneg : 0≤size
  squareIntegrable : ∀ u, Integrable (fun x => ‖represent u x‖^2) measure
  uniformCoefficients : ∀ᵐ x ∂measure, (∀ n, ‖coefficient n x‖≤size) ∧ ‖coefficient₀ x‖≤size
  pointwiseCoefficients : ∀ᵐ x ∂measure, ∀ w : E,
    Tendsto (fun n => coefficient n x w) atTop (𝓝 (coefficient₀ x w))
  measurableNorms : ∀ n u, AEStronglyMeasurable
    (fun x => ‖coefficient n x (represent u x)-coefficient₀ x (represent u x)‖^2) measure
  exactL2Norm : ∀ n u, ‖B n u-B₀ u‖^2 =
    ∫ x, ‖coefficient n x (represent u x)-coefficient₀ x (represent u x)‖^2 ∂measure

theorem matrixMultiplierReadout_strong {B : ℕ → P →L[ℝ] Q} {B₀ : P →L[ℝ] Q}
    (T : MatrixMultiplierReadout X E F B B₀) (u : P) :
    Tendsto (fun n => B n u) atTop (𝓝 (B₀ u)) :=
  matrix_multiplier_strong T.measure T.coefficient T.coefficient₀ (T.represent u)
    _ _ T.size T.size_nonneg (T.squareIntegrable u) T.uniformCoefficients
    (T.pointwiseCoefficients.mono (fun x hx => hx _))
    (fun n => T.measurableNorms n u) (fun n => T.exactL2Norm n u)

end Actual

theorem robin_fixed_index_from_pointwise_chart_coefficients
    {V Hm G K ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    [NormedAddCommGroup Hm] [NormedSpace ℝ Hm]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (A : ChartTransferCore V Hm G K ι)
    (Tmass : MatrixMultiplierReadout X E F A.massWeight A.massWeight₀)
    (Tenergy : MatrixMultiplierReadout X E F A.formWeight A.formWeight₀)
    (Tadjoint : MatrixMultiplierReadout X E F (fun n => (A.formWeight n).adjoint)
      A.formWeight₀.adjoint) :
    Tendsto (fun n => (A.P n).value) atTop (𝓝 A.P₀.value) :=
  robin_chart_fixed_index_converges {
    toChartTransferCore := A
    weightedMassStrong := matrixMultiplierReadout_strong Tmass
    weightedEnergyStrong := matrixMultiplierReadout_strong Tenergy
    weightedAdjointStrong := matrixMultiplierReadout_strong Tadjoint
  }

#print axioms robin_fixed_index_from_pointwise_chart_coefficients
end RobinSmoothing
