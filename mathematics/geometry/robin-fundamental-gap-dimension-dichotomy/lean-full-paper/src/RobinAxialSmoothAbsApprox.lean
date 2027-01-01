import RobinMulLpConvergence
import RobinAxialMultiplier
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 800000
def smoothAbs (δ x : ℝ) : ℝ := Real.sqrt (x^2+δ^2)
theorem smooth_abs_diff {δ : ℝ} (hδ : 0<δ) : ContDiff ℝ 1 (smoothAbs δ) := by
  apply ContDiff.sqrt (by fun_prop) -- replaced below if API differs
  intro x
  positivity
theorem smooth_abs_hasDeriv {δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    HasDerivAt (smoothAbs δ) (x/smoothAbs δ x) x := by
  have H := (((hasDerivAt_id x).pow 2).add_const (δ^2)).sqrt (by positivity : x^2+δ^2≠0)
  convert H using 1
  unfold smoothAbs
  simp
  field_simp
theorem smooth_abs_bounds {δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    |x|≤smoothAbs δ x ∧ smoothAbs δ x≤|x|+δ := by
  unfold smoothAbs
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg δ]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_abs x,mul_nonneg (abs_nonneg x) hδ.le]
theorem smooth_abs_deriv_bound {δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    |deriv (smoothAbs δ) x|≤1 := by
  have hp : 0<smoothAbs δ x := Real.sqrt_pos.2 (by positivity)
  rw [(smooth_abs_hasDeriv hδ x).deriv,abs_div,abs_of_pos hp]
  exact (div_le_one (Real.sqrt_pos.2 (by positivity : 0<x^2+δ^2))).2 (smooth_abs_bounds hδ x).1
theorem smooth_abs_tendsto (x : ℝ) :
    Tendsto (fun δ=>smoothAbs δ x) (𝓝[>](0:ℝ)) (𝓝 |x|) := by
  have H : Continuous (fun δ : ℝ=>smoothAbs δ x) := by unfold smoothAbs; fun_prop
  have H' := H.continuousAt (x:=0)
  simpa [smoothAbs,Real.sqrt_sq_eq_abs] using H'.tendsto.mono_left nhdsWithin_le_nhds
theorem smooth_abs_deriv_tendsto {x : ℝ} (hx : x≠0) :
    Tendsto (fun δ=>deriv (smoothAbs δ) x) (𝓝[>](0:ℝ)) (𝓝 (x/|x|)) := by
  apply ((tendsto_const_nhds (x:=x)).div (smooth_abs_tendsto x) (abs_ne_zero.mpr hx)).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ hδ
  rw [(smooth_abs_hasDeriv hδ x).deriv]
  rfl
#print axioms smooth_abs_diff
#print axioms smooth_abs_hasDeriv
#print axioms smooth_abs_bounds
#print axioms smooth_abs_deriv_bound
#print axioms smooth_abs_tendsto
#print axioms smooth_abs_deriv_tendsto
end RobinFull
