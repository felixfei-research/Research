import RobinLocalizedTrialFormula
import RobinAffineDerivLimit
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem localized_mode_derivatives (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (s:ℝ)
    (hW:1/2≤localizedWidth K β hβ s)
    (hR:DifferentiableAt ℝ (localizedRoof K β hβ) s)
    (hF:DifferentiableAt ℝ (localizedFloor K β hβ) s) :
    DifferentiableAt ℝ (localizedModeFrequency K β hβ) s ∧
      DifferentiableAt ℝ (localizedModeMidline K β hβ) s ∧
      deriv (localizedModeMidline K β hβ) s=(deriv (localizedRoof K β hβ) s+deriv (localizedFloor K β hβ) s)/2 ∧
      |deriv (localizedModeFrequency K β hβ) s|≤8*π*|deriv (localizedRoof K β hβ) s-deriv (localizedFloor K β hβ) s| := by
  have hp:0<β*alignedThickness K:=mul_pos hβ (aligned_thickness_spec K).2.1
  have hWidth:HasDerivAt (localizedWidth K β hβ)
    (deriv (localizedRoof K β hβ) s-deriv (localizedFloor K β hβ) s) s:=by
    rw [show localizedWidth K β hβ=localizedRoof K β hβ-localizedFloor K β hβ from funext (localized_width_eq_graphs K hβ)]
    exact hR.hasDerivAt.sub hF.hasDerivAt
  have hMid:HasDerivAt (localizedModeMidline K β hβ)
    ((deriv (localizedRoof K β hβ) s+deriv (localizedFloor K β hβ) s)/2) s:=(hR.hasDerivAt.add hF.hasDerivAt).div_const 2
  have hD:=moving_frequency_derivative hp (show 0<localizedWidth K β hβ s by linarith)
  have hD':HasDerivAt (movingFrequency (β*alignedThickness K)) (deriv (movingFrequency (β*alignedThickness K)) (localizedWidth K β hβ s)) (localizedWidth K β hβ s):=by
    rw [hD.deriv];exact hD
  have hFreq:HasDerivAt (localizedModeFrequency K β hβ)
    (deriv (movingFrequency (β*alignedThickness K)) (localizedWidth K β hβ s)*
      (deriv (localizedRoof K β hβ) s-deriv (localizedFloor K β hβ) s)) s:=hD'.comp s hWidth
  refine ⟨hFreq.differentiableAt,hMid.differentiableAt,hMid.deriv,?_⟩
  rw [hFreq.deriv,abs_mul]
  exact mul_le_mul_of_nonneg_right (moving_frequency_derivative_abs hp hW) (abs_nonneg _)
theorem localized_mode_derivative_limit (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (s a:ℝ)
    (hW:∀ᶠ n in atTop,1/2≤localizedWidth (K n) (β n) (hβ n) s)
    (hR:∀ᶠ n in atTop,DifferentiableAt ℝ (localizedRoof (K n) (β n) (hβ n)) s)
    (hF:∀ᶠ n in atTop,DifferentiableAt ℝ (localizedFloor (K n) (β n) (hβ n)) s)
    (hRd:Tendsto (fun n=>deriv (localizedRoof (K n) (β n) (hβ n)) s) atTop (𝓝 a))
    (hFd:Tendsto (fun n=>deriv (localizedFloor (K n) (β n) (hβ n)) s) atTop (𝓝 a)) :
    Tendsto (fun n=>deriv (localizedModeFrequency (K n) (β n) (hβ n)) s) atTop (𝓝 0) ∧
      Tendsto (fun n=>deriv (localizedModeMidline (K n) (β n) (hβ n)) s) atTop (𝓝 a) := by
  have h:=hW.and (hR.and hF)
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hUpper:∀ᶠ n in atTop,‖deriv (localizedModeFrequency (K n) (β n) (hβ n)) s‖≤
      8*π*|deriv (localizedRoof (K n) (β n) (hβ n)) s-deriv (localizedFloor (K n) (β n) (hβ n)) s|:=by
      filter_upwards [h] with n hn
      simpa only [Real.norm_eq_abs] using (localized_mode_derivatives (K n) (hβ n) s hn.1 hn.2.1 hn.2.2).2.2.2
    exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hUpper (by simpa using ((hRd.sub hFd).abs.const_mul (8*π)))
  · have H:=(hRd.add hFd).div_const 2
    rw [show (a+a)/2=a by ring] at H
    apply H.congr'
    filter_upwards [h] with n hn
    exact (localized_mode_derivatives (K n) (hβ n) s hn.1 hn.2.1 hn.2.2).2.2.1.symm
#print axioms localized_mode_derivatives
#print axioms localized_mode_derivative_limit
end RobinFull
