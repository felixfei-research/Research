import RobinAxialSmoothAbsApprox
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 800000
def smoothPos (δ x : ℝ) : ℝ := (x+smoothAbs δ x)/2
theorem smooth_pos_diff {δ : ℝ} (hδ : 0<δ) : ContDiff ℝ 1 (smoothPos δ) :=
  (contDiff_id.add (smooth_abs_diff hδ)).div_const 2
theorem smooth_pos_hasDeriv {δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    HasDerivAt (smoothPos δ) ((1+x/smoothAbs δ x)/2) x :=
  ((hasDerivAt_id x).add (smooth_abs_hasDeriv hδ x)).div_const 2
theorem smooth_pos_bounds {δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    max 0 x≤smoothPos δ x ∧ smoothPos δ x≤max 0 x+δ/2 := by
  obtain ⟨h1,h2⟩:=smooth_abs_bounds hδ x
  unfold smoothPos
  rcases le_or_gt 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h1 h2
    rw [max_eq_right hx]
    constructor <;> linarith
  · rw [abs_of_neg hx] at h1 h2
    rw [max_eq_left hx.le]
    constructor <;> linarith
theorem smooth_pos_deriv_bounds {δ : ℝ} (hδ : 0<δ) (x : ℝ) : 0≤deriv (smoothPos δ) x ∧ deriv (smoothPos δ) x≤1 := by
  have H:=abs_le.mp (smooth_abs_deriv_bound hδ x)
  rw [(smooth_abs_hasDeriv hδ x).deriv] at H
  rw [(smooth_pos_hasDeriv hδ x).deriv]
  constructor <;> linarith
theorem smooth_abs_joint_tendsto {l : Filter ℝ} {y : ℝ→ℝ} {x : ℝ}
    (hδ : Tendsto (fun δ : ℝ=>δ) l (𝓝 0)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun δ=>smoothAbs δ (y δ)) l (𝓝 |x|) := by
  have H := Real.continuous_sqrt.continuousAt.tendsto.comp ((hy.pow 2).add (hδ.pow 2))
  simpa [smoothAbs,Function.comp_def,Real.sqrt_sq_eq_abs] using H
theorem smooth_pos_joint_tendsto {l : Filter ℝ} {y : ℝ→ℝ} {x : ℝ}
    (hδ : Tendsto (fun δ : ℝ=>δ) l (𝓝 0)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun δ=>smoothPos δ (y δ)) l (𝓝 (max 0 x)) := by
  have H := (hy.add (smooth_abs_joint_tendsto hδ hy)).div_const 2
  have he : (x+|x|)/2=max 0 x := by
    rcases le_or_gt 0 x with hx|hx
    · rw [abs_of_nonneg hx,max_eq_right hx]; ring
    · rw [abs_of_neg hx,max_eq_left hx.le]; ring
  rw [←he]
  exact H
theorem smooth_pos_deriv_joint_tendsto {y : ℝ→ℝ} {x : ℝ} (hx : x≠0)
    (hy : Tendsto y (𝓝[>](0:ℝ)) (𝓝 x)) :
    Tendsto (fun δ=>deriv (smoothPos δ) (y δ)) (𝓝[>](0:ℝ)) (𝓝 (if 0<x then 1 else 0)) := by
  have H := ((tendsto_const_nhds (x:=(1:ℝ))).add (hy.div
    (smooth_abs_joint_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) hy) (abs_ne_zero.mpr hx))).div_const 2
  have he : (1+x/|x|)/2=(if 0<x then 1 else 0) := by
    rcases lt_or_gt_of_ne hx with h|h
    · rw [if_neg (not_lt.mpr h.le),abs_of_neg h]
      field_simp
      ring
    · rw [if_pos h,abs_of_pos h,div_self hx]
      norm_num
  rw [←he]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ hδ
  rw [(smooth_pos_hasDeriv hδ (y δ)).deriv]
  rfl
#print axioms smooth_pos_diff
#print axioms smooth_pos_hasDeriv
#print axioms smooth_pos_bounds
#print axioms smooth_pos_deriv_bounds
#print axioms smooth_abs_joint_tendsto
#print axioms smooth_pos_joint_tendsto
#print axioms smooth_pos_deriv_joint_tendsto
end RobinFull
