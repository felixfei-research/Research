import HessianSpectral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section

def contactDefect (t : ℝ) : ℝ :=
  -t * Real.cos t - ((t^2-(Real.pi/2)^2)/2) * Real.sin t

theorem contactDefect_deriv (t : ℝ) :
    HasDerivAt contactDefect (((Real.pi/2)^2-t^2-2)/2 * Real.cos t) t := by
  have hp := (((hasDerivAt_id t).pow 2).sub_const ((Real.pi/2)^2)).div_const 2
  have H := ((hasDerivAt_id t).neg.mul (Real.hasDerivAt_cos t)).sub
    (hp.mul (Real.hasDerivAt_sin t))
  convert H using 1 <;> simp [contactDefect] <;> ring

/-- Explicit local quadratic-radius tangent bound, proving the strict sign
without taking any derivative of a supersolution. -/
theorem contact_cotangent_lower {a t : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ Real.pi/2) (ha2 : (Real.pi/2)^2-a^2 ≤ 2)
    (ht : a ≤ t) (hπ : t < Real.pi) :
    (t^2-(Real.pi/2)^2)/2 ≤ -t * (Real.cos t / Real.sin t) := by
  have hD : Continuous contactDefect := by unfold contactDefect; fun_prop
  have hzero : contactDefect (Real.pi/2) = 0 := by simp [contactDefect]
  have hres : 0 ≤ contactDefect t := by
    by_cases H : t ≤ Real.pi/2
    · have hmono : AntitoneOn contactDefect (Icc a (Real.pi/2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hD.continuousOn
          (fun x _ => (contactDefect_deriv x).differentiableAt.differentiableWithinAt)
        intro x hx
        have hx' := interior_subset hx
        rw [(contactDefect_deriv x).deriv]
        apply mul_nonpos_of_nonpos_of_nonneg
        · apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
          nlinarith [hx'.1,ha0]
        · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx'.1,Real.pi_pos],hx'.2⟩
      exact hzero ▸ hmono ⟨ht,H⟩ ⟨ha1,le_rfl⟩ H
    · have H' : Real.pi/2 ≤ t := (lt_of_not_ge H).le
      have hmono : MonotoneOn contactDefect (Icc (Real.pi/2) t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hD.continuousOn
          (fun x _ => (contactDefect_deriv x).differentiableAt.differentiableWithinAt)
        intro x hx
        have hx' := interior_subset hx
        rw [(contactDefect_deriv x).deriv]
        apply mul_nonneg_of_nonpos_of_nonpos
        · apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
          nlinarith [hx'.1,Real.pi_pos]
        · exact (Real.cos_nonpos_of_pi_div_two_le_of_le hx'.1 (by linarith [hx'.2,Real.pi_pos]))
      exact hzero ▸ hmono ⟨le_rfl,H'⟩ ⟨H',le_rfl⟩ H'
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (ha0.trans_le ht) hπ)).2 (sub_nonneg.mp hres)
end
end TruncatedCircumradius
