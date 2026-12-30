import IwaniecActualSmoothLpApprox
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace IwaniecMartin
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualNormClip (B:ℝ) (x:E) : E := (B/max B ‖x‖) • x

theorem actual_norm_clip_zero (B:ℝ) : actualNormClip B (0:E)=0 := by simp [actualNormClip]

theorem actual_norm_clip_continuous (B:ℝ) (hB:0<B) : Continuous (actualNormClip B (E:=E)) := by
  exact (continuous_const.div (continuous_const.max continuous_norm) (fun x=>
    (hB.trans_le (le_max_left B ‖x‖)).ne')).smul continuous_id

theorem actual_norm_clip_norm_le (B:ℝ) (hB:0<B) (x:E) : ‖actualNormClip B x‖≤B := by
  unfold actualNormClip
  have h:0<max B ‖x‖:=hB.trans_le (le_max_left _ _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hB h),div_mul_eq_mul_div]
  exact (div_le_iff₀ h).2 (mul_le_mul_of_nonneg_left (le_max_right _ _) hB.le)

theorem actual_norm_clip_error (B:ℝ) (hB:0<B) (x y:E) (hx:‖x‖≤B) :
    ‖x-actualNormClip B y‖≤2*‖x-y‖ := by
  by_cases hy:‖y‖≤B
  · simp [actualNormClip,max_eq_left hy,hB.ne']; nlinarith [norm_nonneg (x-y)]
  · have hy':B<‖y‖:=lt_of_not_ge hy
    have hn:0<‖y‖:=hB.trans hy'
    have h1:‖y-actualNormClip B y‖=‖y‖-B := by
      rw [actualNormClip,max_eq_right hy'.le]
      have he : y-(B/‖y‖)•y=(1-B/‖y‖)•y := by rw [sub_smul,one_smul]
      rw [he,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hn).2 (by simpa using hy'.le)))]
      field_simp
    have h2:‖y‖-B≤‖x-y‖ := by
      have h:=norm_sub_le y x
      have h3:‖y‖≤‖y-x‖+‖x‖ := by
        have h:=norm_add_le (y-x) x
        simpa using h
      rw [norm_sub_rev y x] at h3
      linarith
    calc
      _≤‖x-y‖+‖y-actualNormClip B y‖ := by
        simpa using norm_add_le (x-y) (y-actualNormClip B y)
      _≤2*‖x-y‖ := by rw [h1];linarith

#print axioms IwaniecMartin.actual_norm_clip_continuous
#print axioms IwaniecMartin.actual_norm_clip_norm_le
#print axioms IwaniecMartin.actual_norm_clip_error
end IwaniecMartin
