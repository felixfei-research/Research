import RobinMovingRootRegularity
noncomputable section
open Set Filter Real
open scoped Topology NNReal
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 1100000
def movingFrequency (p H : ℝ):=2*evenRoot (p*H/2)/H
theorem moving_frequency_derivative {p H : ℝ} (hp:0<p) (hH:0<H) :
    HasDerivAt (movingFrequency p)
      (2/(H^2)*((p*H/2)*deriv evenRoot (p*H/2)-evenRoot (p*H/2))) H := by
  have hη:0<p*H/2:=by positivity
  have hD:=((hasDerivAt_id H).const_mul p).div_const 2
  have hR:HasDerivAt (fun h=>evenRoot (p*h/2)) (deriv evenRoot (p*H/2)*(p/2)) H:=by
    have Hroot : HasDerivAt evenRoot (deriv evenRoot (p*H/2)) (p*H/2) := by rw [(even_root_derivative hη).deriv];exact even_root_derivative hη
    simpa only [Function.comp_apply,id_eq,mul_one] using Hroot.comp H hD
  have HH:= (hR.const_mul 2).div (hasDerivAt_id H) hH.ne'
  unfold movingFrequency
  convert HH using 1 <;> simp only [id_eq] <;> field_simp [hH.ne'] <;> ring
theorem moving_frequency_derivative_abs {p H : ℝ} (hp:0<p) (hH:1/2≤H) :
    |deriv (movingFrequency p) H| ≤8*π := by
  have hH0:0<H:=by linarith
  have hη:0<p*H/2:=by positivity
  have hRoot:=(evenRoot_pos_spec hη).1
  have hR:=even_root_scaled_derivative_bound hη
  rw [(moving_frequency_derivative hp hH0).deriv,abs_mul,abs_of_nonneg (by positivity : 0≤2/H^2)]
  have hB : |p*H/2*deriv evenRoot (p*H/2)-evenRoot (p*H/2)| ≤π/2 := abs_le.mpr ⟨by linarith [hR.1,hRoot.2],by linarith [hR.2,hRoot.1]⟩
  have h1 : 2/H^2≤8:=(div_le_iff₀ (sq_pos_of_pos hH0)).mpr (by nlinarith)
  calc
    _≤(2/H^2)*(π/2):=mul_le_mul_of_nonneg_left hB (by positivity)
    _≤8*(π/2):=mul_le_mul_of_nonneg_right h1 (by positivity)
    _≤8*π:=by linarith [pi_pos]
theorem moving_frequency_abs {p H : ℝ} (hp:0<p) (hH:1/2≤H) :
    0≤movingFrequency p H ∧ movingFrequency p H≤2*π := by
  have hH0:0<H:=by linarith
  have hη:0<p*H/2:=by positivity
  have hR:=(evenRoot_pos_spec hη).1
  unfold movingFrequency
  exact ⟨div_nonneg (mul_nonneg (by norm_num) hR.1.le) hH0.le,
    (div_le_iff₀ hH0).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hH) pi_pos.le,hR.2])⟩
#print axioms moving_frequency_derivative
#print axioms moving_frequency_derivative_abs
#print axioms moving_frequency_abs
end RobinFull
