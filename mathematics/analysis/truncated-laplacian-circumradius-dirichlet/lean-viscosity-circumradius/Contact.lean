import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
open scoped RealInnerProductSpace
namespace TruncatedCircumradius
theorem moveCenter_near_contact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x c v : E} {r h δ : ℝ}
    (hr : 0 ≤ r) (hh : 0 < h) (hx : ‖x-c‖ ≤ r)
    (hd : δ ≤ @inner ℝ E _ (x-c) v) (hs : h * ‖v‖^2 < 2 * δ) :
    ‖x-(c+h • v)‖ < r := by
  rw [← sub_sub]
  have he : ‖x-c-h • v‖^2 =
      ‖x-c‖^2 - 2*h*(@inner ℝ E _ (x-c) v) + h^2*‖v‖^2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    ring
  have hp := mul_lt_mul_of_pos_left hs hh
  have hq := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*h by positivity)
  nlinarith [norm_nonneg (x-c), norm_nonneg (x-c-h • v)]
end TruncatedCircumradius
