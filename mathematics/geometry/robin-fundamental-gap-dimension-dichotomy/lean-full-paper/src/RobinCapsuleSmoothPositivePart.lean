import RobinCapsuleEqOne
import Mathlib.Analysis.Convex.Deriv
noncomputable section
open Set Filter Real
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 2200000
def capSmoothPlus (δ x:ℝ):ℝ:=(x+sqrt (x^2+δ^2))/2
theorem cap_smooth_plus_bounds {δ:ℝ} (hδ:0<δ) (x:ℝ):
    max 0 x≤capSmoothPlus δ x ∧ capSmoothPlus δ x≤max 0 x+δ/2 := by
  have h1:|x|≤sqrt (x^2+δ^2):=le_sqrt_of_sq_le (by rw [sq_abs];nlinarith)
  have h2:sqrt (x^2+δ^2)≤|x|+δ:=(sqrt_le_iff).2 ⟨by positivity,by nlinarith [sq_abs x,mul_nonneg (abs_nonneg x) hδ.le]⟩
  unfold capSmoothPlus
  by_cases hx:0≤x
  · rw [max_eq_right hx,abs_of_nonneg hx] at *
    constructor <;> linarith
  · have hx':x≤0:=le_of_not_ge hx
    rw [max_eq_left hx',abs_of_nonpos hx'] at *
    constructor <;> linarith
theorem cap_smooth_plus_smooth {δ:ℝ} (hδ:0<δ):ContDiff ℝ ⊤ (capSmoothPlus δ) := by
  unfold capSmoothPlus
  have H:ContDiff ℝ ⊤ (fun x:ℝ=>x^2+δ^2):=(contDiff_id.pow 2).add contDiff_const
  exact (contDiff_id.add (H.sqrt (fun x=>by positivity))).div_const _
theorem cap_sqrt_quadratic_deriv {δ:ℝ} (hδ:0<δ) (x:ℝ):
    deriv (fun y:ℝ=>sqrt (y^2+δ^2)) x=x/sqrt (x^2+δ^2) := by
  have H:=(((hasDerivAt_id x).pow 2).add_const (δ^2)).sqrt (by change x^2+δ^2≠0;positivity)
  simp only [id_eq,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one] at H
  convert H.deriv using 1
  field_simp [(sqrt_pos.2 (show 0<x^2+δ^2 by positivity)).ne']
theorem cap_sqrt_quadratic_convex {δ:ℝ} (hδ:0<δ):
    ConvexOn ℝ univ (fun x:ℝ=>sqrt (x^2+δ^2)) := by
  apply convexOn_of_deriv2_nonneg' convex_univ
  · intro x _
    exact ((((hasDerivAt_id x).pow 2).add_const (δ^2)).sqrt (by change x^2+δ^2≠0;positivity)).differentiableAt.differentiableWithinAt
  · rw [funext (cap_sqrt_quadratic_deriv hδ)]
    intro x _
    exact ((hasDerivAt_id x).div ((((hasDerivAt_id x).pow 2).add_const (δ^2)).sqrt (by change x^2+δ^2≠0;positivity)) (sqrt_pos.2 (show 0<x^2+δ^2 by positivity)).ne').differentiableAt.differentiableWithinAt
  · intro x _
    change 0≤deriv (deriv (fun y:ℝ=>sqrt (y^2+δ^2))) x
    rw [funext (cap_sqrt_quadratic_deriv hδ)]
    have hs:0<sqrt (x^2+δ^2):=sqrt_pos.2 (by positivity)
    have H:HasDerivAt (fun y:ℝ=>sqrt (y^2+δ^2)) (x/sqrt (x^2+δ^2)) x:=by
      rw [←cap_sqrt_quadratic_deriv hδ]
      exact ((((hasDerivAt_id x).pow 2).add_const (δ^2)).sqrt (by change x^2+δ^2≠0;positivity)).differentiableAt.hasDerivAt
    have HH:=((hasDerivAt_id x).div H hs.ne').deriv
    change deriv (fun y=>y/sqrt (y^2+δ^2)) x=_ at HH
    rw [HH]
    apply div_nonneg _ (sq_nonneg _)
    simp only [id_eq,one_mul]
    apply (le_of_mul_le_mul_right _ hs)
    have E: x*(x/sqrt (x^2+δ^2))*sqrt (x^2+δ^2)=x^2:=by field_simp [hs.ne']
    rw [sub_mul,←sq,E,sq_sqrt (by positivity:0≤x^2+δ^2)]
    nlinarith
theorem cap_smooth_plus_convex {δ:ℝ} (hδ:0<δ):ConvexOn ℝ univ (capSmoothPlus δ) := by
  have H:ConvexOn ℝ univ (fun x:ℝ=>x+sqrt (x^2+δ^2)):=(convexOn_id convex_univ).add (cap_sqrt_quadratic_convex hδ)
  convert H.smul (c:=1/2) (by norm_num) using 1
  funext x
  unfold capSmoothPlus
  simp [smul_eq_mul,id]
  ring
#print axioms cap_smooth_plus_bounds
#print axioms cap_smooth_plus_smooth
#print axioms cap_sqrt_quadratic_deriv
#print axioms cap_sqrt_quadratic_convex
#print axioms cap_smooth_plus_convex
end RobinFull
