import RobinSmoothPosApprox
import RobinThinWeights
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open RobinThin
set_option maxHeartbeats 800000
def smoothWall (D κ ε δ x : ℝ) : ℝ :=
  Real.exp (κ/(Real.sqrt ε)*smoothPos δ (D/4-smoothAbs δ x))
theorem smooth_wall_diff {D κ ε δ : ℝ} (hδ : 0<δ) :
    ContDiff ℝ 1 (smoothWall D κ ε δ) := by
  unfold smoothWall
  exact Real.contDiff_exp.comp (contDiff_const.mul ((smooth_pos_diff hδ).comp (contDiff_const.sub (smooth_abs_diff hδ))))
theorem smooth_wall_hasDeriv {D κ ε δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    HasDerivAt (smoothWall D κ ε δ)
      (-(κ/Real.sqrt ε)*deriv (smoothPos δ) (D/4-smoothAbs δ x)*deriv (smoothAbs δ) x*smoothWall D κ ε δ x) x := by
  have H := (smooth_abs_hasDeriv hδ x).const_sub (D/4)
  have H' := ((smooth_pos_hasDeriv hδ (D/4-smoothAbs δ x)).comp x H).const_mul (κ/Real.sqrt ε)
  have H'' := H'.exp
  rw [←(smooth_pos_hasDeriv hδ (D/4-smoothAbs δ x)).deriv,←(smooth_abs_hasDeriv hδ x).deriv] at H''
  convert H'' using 1 <;> simp [smoothWall] <;> ring
def smoothWallBound (D κ ε : ℝ) : ℝ := Real.exp (κ/Real.sqrt ε*(D/4+1))
theorem smooth_wall_bound {D κ ε δ : ℝ} (hD : 0<D) (hκ : 0≤κ) (hδ : 0<δ) (hδ1 : δ≤1) (x : ℝ) :
    |smoothWall D κ ε δ x|≤smoothWallBound D κ ε := by
  unfold smoothWall smoothWallBound
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hκ (Real.sqrt_nonneg _))
  have H := (smooth_pos_bounds hδ (D/4-smoothAbs δ x)).2
  have H1 : max 0 (D/4-smoothAbs δ x)≤D/4 :=
    max_le (by positivity) (sub_le_self _ (Real.sqrt_nonneg _))
  linarith
theorem smooth_wall_deriv_bound {D κ ε δ : ℝ} (hD : 0<D) (hκ : 0≤κ) (hδ : 0<δ) (hδ1 : δ≤1) (x : ℝ) :
    |deriv (smoothWall D κ ε δ) x|≤(κ/Real.sqrt ε)*smoothWallBound D κ ε := by
  rw [(smooth_wall_hasDeriv hδ x).deriv]
  simp only [abs_mul,abs_neg,abs_of_nonneg (div_nonneg hκ (Real.sqrt_nonneg _))]
  have h1 := smooth_pos_deriv_bounds hδ (D/4-smoothAbs δ x)
  rw [abs_of_nonneg h1.1]
  have h2:=smooth_abs_deriv_bound hδ x
  have H : κ/Real.sqrt ε*deriv (smoothPos δ) (D/4-smoothAbs δ x)*|deriv (smoothAbs δ) x|≤κ/Real.sqrt ε :=
    (mul_le_of_le_one_right (mul_nonneg (div_nonneg hκ (Real.sqrt_nonneg _)) h1.1) h2).trans
      (mul_le_of_le_one_right (div_nonneg hκ (Real.sqrt_nonneg _)) h1.2)
  exact mul_le_mul H (smooth_wall_bound hD hκ hδ hδ1 x) (abs_nonneg _) (div_nonneg hκ (Real.sqrt_nonneg _))
theorem smooth_wall_tendsto (D κ ε x : ℝ) :
    Tendsto (fun δ=>smoothWall D κ ε δ x) (𝓝[>](0:ℝ)) (𝓝 (wall D κ ε x)) := by
  have hd : Tendsto (fun δ : ℝ=>δ) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have H := smooth_pos_joint_tendsto hd ((tendsto_const_nhds (x:=D/4)).sub (smooth_abs_tendsto x))
  exact Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=κ/Real.sqrt ε)).mul H)
theorem smooth_wall_deriv_tendsto {D κ ε x : ℝ} (hx0 : x≠0) (hx : |x|≠D/4) :
    Tendsto (fun δ=>deriv (smoothWall D κ ε δ) x) (𝓝[>](0:ℝ)) (𝓝 (wallSlope D κ ε x)) := by
  have hy : D/4-|x|≠0:=sub_ne_zero.mpr hx.symm
  have H1 := smooth_pos_deriv_joint_tendsto hy ((tendsto_const_nhds (x:=D/4)).sub (smooth_abs_tendsto x))
  have H2 := smooth_abs_deriv_tendsto hx0
  have H3 := smooth_wall_tendsto D κ ε x
  have H:=(((tendsto_const_nhds (x:= -(κ/Real.sqrt ε))).mul H1).mul H2).mul H3
  have he : -(κ/Real.sqrt ε)*(if 0<D/4-|x| then 1 else 0)*(x/|x|)*wall D κ ε x=wallSlope D κ ε x := by
    unfold wallSlope
    by_cases h : |x|<D/4
    · rw [if_pos (sub_pos.mpr h),if_pos h,mul_one]
      by_cases hx' : x<0
      · rw [if_pos hx',abs_of_neg hx']
        field_simp
      · rw [if_neg hx',abs_of_nonneg (le_of_not_gt hx'),div_self hx0]
        ring
    · simp [h,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt h))]
  rw [he] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ hδ
  rw [(smooth_wall_hasDeriv hδ x).deriv]
#print axioms smooth_wall_diff
#print axioms smooth_wall_hasDeriv
#print axioms smooth_wall_bound
#print axioms smooth_wall_deriv_bound
#print axioms smooth_wall_tendsto
#print axioms smooth_wall_deriv_tendsto
end RobinFull
