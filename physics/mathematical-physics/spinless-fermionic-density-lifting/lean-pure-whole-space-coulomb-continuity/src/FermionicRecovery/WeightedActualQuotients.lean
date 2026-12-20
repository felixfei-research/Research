import FermionicRecovery.ActualStrongDifferenceQuotients
import FermionicCompactness.WeakEnergyClosedUnderActualL2

/-!
# Preserve literal weighted derivative energies without differentiating a ratio

A shift moves the translated weight onto the unshifted physical
argument and exchanges the positive quotient with its negative-direction
counterpart. Square-integrable convergence of the actual quotients then
takes these weighted energies to the true weighted derivative energy.
The separate asymptotic-bound extractor applies to a real multiplier
difference, without presupposing any derivative of that product.
-/
open MeasureTheory Filter Set Function
open scoped ContDiff Topology
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1100000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem literal_weighted_quotient_translation
    (v : X) (w u : X → ℝ) (k : ℕ)
    (hTr : ∀ s : X, MeasurePreserving (fun x : X => x+s) μ μ) :
    (∫ x, (w (x+positiveShiftStep k • v)*literalForwardQuotient v u k x)^2 ∂μ) =
    ∫ x, (w x*literalForwardQuotient (-v) u k x)^2 ∂μ := by
  let h := positiveShiftStep k
  let e := MeasurableEquiv.addRight (h • v)
  have he : MeasurePreserving e μ μ := hTr (h • v)
  let F (x : X) := (w x*literalForwardQuotient (-v) u k x)^2
  have hE := he.integral_comp' F
  have hPoint (x : X) :
      F (e x) = (w (x+h • v)*literalForwardQuotient v u k x)^2 := by
    change (w (x+h • v)*((u ((x+h • v)+h • (-v))-u (x+h • v))/h))^2 =
      (w (x+h • v)*((u (x+h • v)-u x)/h))^2
    rw [smul_neg,add_neg_cancel_right]
    ring
  simpa only [hPoint] using hE

private theorem unif_bounded_real_mul_memLp
    (w f : X → ℝ) (hw : Measurable w) (hf : Measurable f)
    (hB : ∀ x, |w x|≤1) (hf₂ : Integrable (fun x => (f x)^2) μ) :
    MemLp (fun x => w x*f x) 2 μ := by
  apply (memLp_two_iff_integrable_sq (hw.mul hf).aestronglyMeasurable).mpr
  apply hf₂.mono' ((hw.mul hf).pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
    have hW : (w x)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using
        (sq_le_sq₀ (abs_nonneg (w x)) zero_le_one).mpr (hB x)
    exact (mul_le_mul_of_nonneg_right hW (sq_nonneg (f x))).trans_eq (one_mul _)

theorem literal_weighted_energy_convergence_of_strong_real_squares
    (w : X → ℝ) (hw : Measurable w) (hB : ∀ x, |w x|≤1)
    (f : ℕ → X → ℝ) (a : X → ℝ)
    (hf : ∀ k, Measurable (f k)) (ha : Measurable a)
    (hf₂ : ∀ k, Integrable (fun x => (f k x)^2) μ)
    (ha₂ : Integrable (fun x => (a x)^2) μ)
    (hStrong : Tendsto (fun k => ∫ x, (f k x-a x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, (w x*f k x)^2 ∂μ) atTop (𝓝 (∫ x, (w x*a x)^2 ∂μ)) := by
  let F (k : ℕ) (x : X) := w x*f k x
  let A (x : X) := w x*a x
  have hF (k : ℕ) : MemLp (F k) 2 μ := unif_bounded_real_mul_memLp w (f k) hw (hf k) hB (hf₂ k)
  have hA : MemLp A 2 μ := unif_bounded_real_mul_memLp w a hw ha hB ha₂
  have hDiff : Tendsto (fun k => ∫ x, (F k x-A x)^2 ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ hStrong
    intro k
    have hL := (hF k).sub hA
    have hR := ((memLp_two_iff_integrable_sq (hf k).aestronglyMeasurable).mpr (hf₂ k)).sub
      ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha₂)
    apply integral_mono hL.integrable_sq hR.integrable_sq
    intro x
    change (w x*f k x-w x*a x)^2 ≤ (f k x-a x)^2
    rw [← mul_sub,mul_pow]
    have hW : (w x)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using
        (sq_le_sq₀ (abs_nonneg (w x)) zero_le_one).mpr (hB x)
    exact (mul_le_mul_of_nonneg_right hW (sq_nonneg (f k x-a x))).trans_eq (one_mul _)
  have hL := strong_real_L2_from_actual_square_difference F A hF hA hDiff
  simpa only [actual_realL2_norm_sq,F,A] using (hL.norm.pow 2)

theorem actual_weak_derivative_from_asymptotic_quotient_bounds
    (v : X) (u : X → ℝ) (hu : Measurable u) (hu₂ : Integrable (fun x => u x^2) μ)
    (hTr : ∀ w : X, MeasurePreserving (fun x : X => x+w) μ μ)
    (E : ℕ → ℝ) (K : ℝ) (hE : Tendsto E atTop (𝓝 K))
    (hBound : ∀ᶠ k in atTop, (∫ x, (literalForwardQuotient v u k x)^2 ∂μ) ≤ E k) :
    ∃ a : X → ℝ, Measurable a ∧ Integrable (fun x => a x^2) μ ∧
      IsWeakDirectionalDerivative (μ := μ) v u a ∧ (∫ x, a x^2 ∂μ) ≤ K := by
  have hBefore : ∀ᶠ k in atTop, (0:ℝ) ≤ E k := by
    filter_upwards [hBound] with k hk
    have hNonneg : 0 ≤ ∫ x, (literalForwardQuotient v u k x)^2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    exact hNonneg.trans hk
  have hK : 0 ≤ K := ge_of_tendsto hE hBefore
  have hU := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hu₂
  have hPair (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hKφ : HasCompactSupport φ) :
      |∫ x, fderiv ℝ φ x v*u x ∂μ| ≤ √K*√(∫ x, φ x^2 ∂μ) := by
    have hφL : MemLp φ 2 μ := actualSmoothTest_memLp (μ := μ) ⟨φ,hφ,hKφ⟩
    have hLimit := (actual_shiftQuotient_smooth_literal_limit u hu hu₂ v hTr φ hφ hKφ).abs
    rw [abs_neg] at hLimit
    have hEL := ((Real.continuous_sqrt.continuousAt.tendsto.comp hE).mul_const
      (√(∫ x, φ x^2 ∂μ)))
    apply le_of_tendsto_of_tendsto hLimit hEL
    filter_upwards [hBound] with k hk
    have hQ := literalForwardQuotient_memLp v u hu hu₂ hTr k
    have hI := actual_realLp_pairing_abs_le (literalForwardQuotient v u k) φ hQ hφL
    have hC := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hk) (Real.sqrt_nonneg (∫ x, φ x^2 ∂μ))
    simpa only [mul_comm] using hI.trans hC
  obtain ⟨a,ha,ha₂,hW,haK⟩ := weakDirectionalDerivative_of_bounded_test_pairing v u hU
    (√K) (Real.sqrt_nonneg _) hPair
  exact ⟨a,ha,ha₂,hW,by simpa only [Real.sq_sqrt hK] using haK⟩

end FermionicRecovery
