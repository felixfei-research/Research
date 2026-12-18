import AxialCompare
import Mathlib.Analysis.Convex.Jensen
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
theorem positive_supersolution_concave {Ω : Set V} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    {μ : ℝ} (hμ : 0 < μ) {u : V → ℝ} (hu : LowerSemicontinuousOn u Ω)
    (hp : ∀ z ∈ Ω, 0 < u z) (hv : LargestHessianSupersolution Ω μ u) :
    ConcaveOn ℝ Ω u := by
  refine ⟨hc,?_⟩
  intro x hx y hy a b ha hb hab
  by_cases heq : y = x
  · subst y
    rw [← add_smul,hab,one_smul,← add_smul,hab,one_smul]
  let d := ‖y-x‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  let e := d⁻¹ • (y-x)
  have he : ‖e‖ = 1 := by
    simp [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),d, inv_mul_cancel₀ hd.ne']
  have hparam (t : ℝ) : x+t • e = (1-t/d) • x + (t/d) • y := by
    dsimp [e]
    rw [smul_smul,← div_eq_mul_inv,smul_sub,sub_smul,one_smul]
    abel
  have hseg (t) (ht : t ∈ Icc 0 d) : x+t • e ∈ Ω := by
    rw [hparam]
    apply hc hx hy _ (div_nonneg ht.1 hd.le) (by ring)
    exact sub_nonneg.mpr ((div_le_one hd).2 ht.2)
  let w := fun t : ℝ => u x + t * ((u y-u x)/d)
  have hwC : ContDiff ℝ 2 w := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hwD : ∀ t, HasDerivAt w ((u y-u x)/d) t := by
    intro t
    convert ((hasDerivAt_id t).mul_const ((u y-u x)/d)).const_add (u x) using 1
    simp
  have hdw : deriv w = fun _ => (u y-u x)/d := funext fun t => (hwD t).deriv
  have hwp (t) (ht : t ∈ Icc 0 d) : 0 < w t := by
    have h1 : 0 ≤ 1-t/d := sub_nonneg.mpr ((div_le_one hd).2 ht.2)
    have h2 : 0 ≤ t/d := div_nonneg ht.1 hd.le
    have hident : w t = (1-t/d)*u x+(t/d)*u y := by dsimp [w]; ring
    rw [hident]
    by_cases h : t = 0
    · simp [h,hp _ hx]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 (hp _ hx).le)
        (mul_pos (div_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) hd) (hp _ hy))
  have hend : x+d • e = y := by
    rw [hparam,div_self hd.ne',sub_self,zero_smul,one_smul,zero_add]
  have hwb : w d = u y := by
    dsimp [w]
    field_simp [hd.ne']
    <;> ring
  have H := axial_comparison ho hμ.le hu hp hv he hd hseg hwC
    (fun t => (hwD t).differentiableAt)
    (by rw [hdw]; exact (differentiable_const _ : Differentiable ℝ (fun _ : ℝ => (u y-u x)/d))) hwp
    (by simp [w]) (by rw [hend,hwb])
    (by intro t ht; rw [hdw,deriv_const,zero_add]; exact mul_pos hμ (hwp t (Ioo_subset_Icc_self ht)))
  have hbd : b ≤ 1 := by linarith
  have hm : b*d ∈ Icc 0 d := ⟨mul_nonneg hb hd.le,by nlinarith⟩
  have hpar : x+(b*d) • e = a • x + b • y := by
    rw [hparam,mul_div_cancel_right₀ b hd.ne',show 1-b=a by linarith]
  have H' := H _ hm
  rw [hpar] at H'
  change a*u x+b*u y ≤ u (a • x+b • y)
  convert H' using 1
  dsimp [w]
  field_simp [hd.ne']
  <;> rw [show a = 1-b by linarith] <;> ring
end
end TruncatedCircumradius
