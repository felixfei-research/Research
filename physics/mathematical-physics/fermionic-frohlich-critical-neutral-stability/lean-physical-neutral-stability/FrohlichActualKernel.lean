import FrohlichActualDirectionKinetic
import NeutralFrohlichActualShortProfileScaling
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

def actualTent (x:PhysSpace):ℝ:=max (1-‖x‖) 0

theorem actual_tent_continuous:Continuous actualTent:=(continuous_const.sub continuous_norm).max continuous_const

theorem actual_tent_nonneg(x:PhysSpace):0≤actualTent x:=le_max_right _ _

theorem actual_tent_support:Function.support actualTent ⊆ closedBall 0 1:=by
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! hn
  exact hx (max_eq_right (by linarith [hn]))

theorem actual_tent_compact:HasCompactSupport actualTent:=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) actual_tent_support

theorem actual_tent_int_pos:0<∫ x,actualTent x:=by
  rw [integral_pos_iff_support_of_nonneg (fun x=>actual_tent_nonneg x)
    (actual_tent_continuous.integrable_of_hasCompactSupport actual_tent_compact)]
  have H:ball (0:PhysSpace) 1⊆Function.support actualTent:=by
    intro x hx
    rw [mem_ball,dist_zero_right] at hx
    exact ne_of_gt (lt_of_lt_of_le (by linarith :0<1-‖x‖) (le_max_left _ _))
  exact (Metric.isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).trans_le (measure_mono H)

def actualLTKernel(x:PhysSpace):ℝ:=(∫ y,actualTent y)⁻¹*actualTent x

theorem actual_lt_kernel_cont:Continuous actualLTKernel:=continuous_const.mul actual_tent_continuous
theorem actual_lt_kernel_compact:HasCompactSupport actualLTKernel:=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
  intro x hx
  exact actual_tent_support (fun h=>hx (by simp [actualLTKernel,h]))
theorem actual_lt_kernel_nonneg(x:PhysSpace):0≤actualLTKernel x:=
  mul_nonneg (inv_nonneg.mpr actual_tent_int_pos.le) (actual_tent_nonneg x)
theorem actual_lt_kernel_even(x:PhysSpace):actualLTKernel (-x)=actualLTKernel x:=by simp [actualLTKernel,actualTent]
theorem actual_lt_kernel_norm:(∫ x,actualLTKernel x)=1:=by
  unfold actualLTKernel
  rw [integral_const_mul,inv_mul_cancel₀ actual_tent_int_pos.ne']
theorem actual_lt_kernel_sq_pos:0<∫ x,actualLTKernel x^2:=by
  rw [integral_pos_iff_support_of_nonneg (fun x=>sq_nonneg _) ((actual_lt_kernel_cont.pow 2).integrable_of_hasCompactSupport
    (actual_lt_kernel_compact.comp_left (g:=fun x:ℝ=>x^2) (by simp)))]
  have H:ball (0:PhysSpace) 1⊆Function.support (fun x=>actualLTKernel x^2):=by
    intro x hx
    rw [mem_ball,dist_zero_right] at hx
    have h:0<actualTent x:=(lt_of_lt_of_le (by linarith :0<1-‖x‖) (le_max_left _ _))
    exact pow_ne_zero _ (mul_ne_zero (inv_ne_zero actual_tent_int_pos.ne') h.ne')
  exact (Metric.isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).trans_le (measure_mono H)

theorem actual_lt_kernel_second_moment:(∫ x,actualLTKernel x*‖x‖^2)≤1:=by
  rw [←actual_lt_kernel_norm]
  have hC:HasCompactSupport (fun x=>actualLTKernel x*‖x‖^2):=
    HasCompactSupport.of_support_subset_isCompact actual_lt_kernel_compact.isCompact
      (fun x hx=>subset_tsupport _ (fun h=>hx (by simp [h])))
  apply integral_mono ((actual_lt_kernel_cont.mul (continuous_norm.pow 2)).integrable_of_hasCompactSupport hC)
    (actual_lt_kernel_cont.integrable_of_hasCompactSupport actual_lt_kernel_compact)
  intro x
  by_cases H:‖x‖≤1
  · nlinarith only [sq_nonneg (‖x‖),norm_nonneg x,H,actual_lt_kernel_nonneg x,
      mul_nonneg (actual_lt_kernel_nonneg x) (show 0≤1-‖x‖^2 by nlinarith [norm_nonneg x])]
  · have ht:actualTent x=0:=max_eq_right (by linarith)
    simp [actualLTKernel,ht]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_tent_int_pos
#print axioms NeutralFrohlichFock.actual_lt_kernel_norm
#print axioms NeutralFrohlichFock.actual_lt_kernel_sq_pos
#print axioms NeutralFrohlichFock.actual_lt_kernel_second_moment
