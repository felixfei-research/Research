import RobinLocalizedTrialAxial
import RobinUniformGraphDerivatives
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem localized_trial_axial_bound (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    {g:ℝ→ℝ} {G D C:ℝ} (hG:0≤G) (hD:0≤D) (hC:0≤C)
    {z:Point 2} (hW:1/2≤localizedWidth K β hβ (euclideanX z))
    (hY:|euclideanY z|≤1) (hM:|localizedModeMidline K β hβ (euclideanX z)|≤1)
    (hg:|g (euclideanX z)|≤G) (hd:|deriv g (euclideanX z)|≤D)
    (hR:DifferentiableAt ℝ (localizedRoof K β hβ) (euclideanX z))
    (hF:DifferentiableAt ℝ (localizedFloor K β hβ) (euclideanX z))
    (hRd:|deriv (localizedRoof K β hβ) (euclideanX z)|≤C)
    (hFd:|deriv (localizedFloor K β hβ) (euclideanX z)|≤C) :
    |localizedModeAxial K β hβ g z|≤D+G*(34*π*C) := by
  let x:=euclideanX z
  let y:=euclideanY z
  let f:=localizedModeFrequency K β hβ
  let m:=localizedModeMidline K β hβ
  have hp:0<β*alignedThickness K:=mul_pos hβ (aligned_thickness_spec K).2.1
  have hB:=moving_frequency_abs hp hW
  have hK:|f x|≤2*π:=by change |movingFrequency (β*alignedThickness K) (localizedWidth K β hβ (euclideanX z))|≤2*π;rw [abs_of_nonneg hB.1];exact hB.2
  have H:=localized_mode_derivatives K hβ x hW hR hF
  have hMd:|deriv m x|≤C:=by
    change |deriv (localizedModeMidline K β hβ) x|≤C
    rw [H.2.2.1,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (abs_add_le _ _).trans (by linarith)
  have hKd:|deriv f x|≤16*π*C:=by
    apply H.2.2.2.trans
    have hRF:|deriv (localizedRoof K β hβ) x-deriv (localizedFloor K β hβ) x|≤2*C:=(abs_sub _ _).trans (by linarith)
    calc
      _≤8*π*(2*C):=mul_le_mul_of_nonneg_left hRF (by positivity)
      _=_:=by ring
  have hY':|y-m x|≤2:=(abs_sub _ _).trans (by linarith)
  have hX:|deriv f x*(y-m x)-f x*deriv m x|≤34*π*C:=by
    calc
      _≤|deriv f x| *|y-m x| +|f x| *|deriv m x|:=by simpa only [abs_mul] using abs_sub (deriv f x*(y-m x)) (f x*deriv m x)
      _≤(16*π*C)*2+(2*π)*C:=add_le_add (mul_le_mul hKd hY' (abs_nonneg _) (by positivity)) (mul_le_mul hK hMd (abs_nonneg _) (by positivity))
      _=_:=by ring
  change |deriv g x*cos (f x*(y-m x))-g x*sin (f x*(y-m x))*(deriv f x*(y-m x)-f x*deriv m x)|≤_
  calc
    _≤|deriv g x| *|cos (f x*(y-m x))| +|g x| *|sin (f x*(y-m x))| *|deriv f x*(y-m x)-f x*deriv m x|:=by
      simpa only [abs_mul] using abs_sub (deriv g x*cos (f x*(y-m x))) (g x*sin (f x*(y-m x))*(deriv f x*(y-m x)-f x*deriv m x))
    _≤D*1+G*1*(34*π*C):=add_le_add (mul_le_mul hd (abs_cos_le_one _) (abs_nonneg _) hD)
      (mul_le_mul (mul_le_mul hg (abs_sin_le_one _) (abs_nonneg _) hG) hX (abs_nonneg _) (by positivity))
    _=_:=by ring
#print axioms localized_trial_axial_bound
end RobinFull
