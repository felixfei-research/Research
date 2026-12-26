import ScottAmbientRadial
import Mathlib.Analysis.Complex.Trigonometric

namespace ScottActual
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

def fourierPhase (k x : Space) : ℂ := Complex.exp ((⟪k,x⟫_ℝ : ℂ)*Complex.I)

theorem phase_norm (k x:Space) : ‖fourierPhase k x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_continuous (x:Space) : Continuous (fun k => fourierPhase k x) := by
  unfold fourierPhase
  fun_prop

theorem exp_imag_difference_le (a b:ℝ) :
    ‖Complex.exp ((a:ℂ)*Complex.I)-Complex.exp ((b:ℂ)*Complex.I)‖ ≤
      min 2 (2*|a-b|) := by
  have tri : ‖Complex.exp ((a:ℂ)*Complex.I)-Complex.exp ((b:ℂ)*Complex.I)‖ ≤2 := by
    calc
      _ ≤ ‖Complex.exp ((a:ℂ)*Complex.I)‖ + ‖Complex.exp ((b:ℂ)*Complex.I)‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I];norm_num
  apply le_min tri
  by_cases h:|a-b|≤1
  · have he : Complex.exp ((a:ℂ)*Complex.I)-Complex.exp ((b:ℂ)*Complex.I) =
        Complex.exp ((b:ℂ)*Complex.I)*(Complex.exp (((a-b:ℝ):ℂ)*Complex.I)-1) := by
      rw [mul_sub,mul_one,←Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    have hx : ‖(((a-b:ℝ):ℂ)*Complex.I)‖ = |a-b| := by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have hx1 := Complex.norm_exp_sub_one_le (x:=((a-b:ℝ):ℂ)*Complex.I) (hx ▸ h)
    rwa [hx] at hx1
  · exact tri.trans (by linarith)

theorem phase_difference_le (k x y:Space) :
    ‖fourierPhase k x-fourierPhase k y‖ ≤ min 2 (2*‖k‖*dist x y) := by
  have h := exp_imag_difference_le ⟪k,x⟫_ℝ ⟪k,y⟫_ℝ
  have hi : |⟪k,x⟫_ℝ-⟪k,y⟫_ℝ| ≤ ‖k‖*dist x y := by
    rw [←inner_sub_right,dist_eq_norm]
    exact abs_real_inner_le_norm _ _
  exact h.trans (min_le_min_left _ (by nlinarith))

def ambientWeight (k : Space) : ℝ := 1+‖k‖^2

theorem ambientWeight_pos (k:Space) : 0<ambientWeight k := by
  unfold ambientWeight
  positivity

def ambientBase (k : Space) : ℝ := (ambientWeight k)⁻¹

def ambientDiff (x y k:Space) : ℝ :=
  ‖fourierPhase k x-fourierPhase k y‖ / ambientWeight k

theorem ambientBase_nonneg (k:Space) : 0≤ambientBase k := by
  unfold ambientBase
  exact inv_nonneg.mpr (ambientWeight_pos k).le

theorem ambientDiff_nonneg (x y k:Space) : 0≤ambientDiff x y k :=
  div_nonneg (norm_nonneg _) (ambientWeight_pos k).le

theorem ambientBase_memLp : MemLp ambientBase 2 volume := by
  apply (memLp_two_iff_integrable_sq (by
    unfold ambientBase ambientWeight
    exact (continuous_const.add (continuous_norm.pow 2)).inv₀
      (fun k=> ne_of_gt (ambientWeight_pos k)) |>.aestronglyMeasurable)).2
  have h:=ambient_radial_base_integral.1
  convert h using 1
  funext k
  unfold ambientBase ambientWeight ScottTagged.baseRadial
  rw [inv_pow, one_div]

theorem ambientBase_square_bound :
    (∫ k,ambientBase k ^ 2) ≤ 6*unitVolume := by
  have h:=ambient_radial_base_integral.2
  convert h using 1
  congr 1
  funext k
  unfold ambientBase ambientWeight ScottTagged.baseRadial
  rw [inv_pow, one_div]

theorem phase_difference_square_bound (k x y:Space) :
    ambientDiff x y k ^ 2 ≤ ScottTagged.fourierRadial (2*dist x y) ‖k‖ := by
  have h:=phase_difference_le k x y
  have hn : 0≤‖fourierPhase k x-fourierPhase k y‖ := norm_nonneg _
  have h1 : ‖fourierPhase k x-fourierPhase k y‖ ^ 2 ≤ 4 := by
    have hle := h.trans (min_le_left _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by positivity :0≤2+‖fourierPhase k x-fourierPhase k y‖)]
  have h2 : ‖fourierPhase k x-fourierPhase k y‖ ^ 2 ≤ ‖k‖^2*(2*dist x y)^2 := by
    have hle := h.trans (min_le_right _ _)
    have hs := mul_nonneg (sub_nonneg.mpr hle) (show 0≤2*‖k‖*dist x y+‖fourierPhase k x-fourierPhase k y‖ by positivity)
    nlinarith
  have hp := ambientWeight_pos k
  unfold ambientDiff ScottTagged.fourierRadial ambientWeight at *
  rw [div_pow]
  apply div_le_div_of_nonneg_right (le_min h1 h2) (sq_nonneg _)

theorem ambientDiff_memLp_bound (x y:Space) :
    MemLp (ambientDiff x y) 2 volume ∧
    (∫ k,ambientDiff x y k ^ 2) ≤ 30*unitVolume*dist x y := by
  by_cases hx:x=y
  · subst y
    have he : ambientDiff x x = fun _ => 0 := by
      funext k
      simp [ambientDiff]
    rw [he]
    simp
  have hp : 0<2*dist x y := by exact mul_pos (by norm_num) (dist_pos.mpr hx)
  have hR := ambient_radial_difference_integral hp
  have hcont : Continuous (ambientDiff x y) := by
    unfold ambientDiff
    exact ((phase_continuous x).sub (phase_continuous y)).norm.div
      (by unfold ambientWeight;fun_prop) (fun k=>ne_of_gt (ambientWeight_pos k))
  have hInt : Integrable (fun k=>ambientDiff x y k ^ 2) := by
    apply Integrable.mono' hR.1 (hcont.pow 2).aestronglyMeasurable
    filter_upwards [] with k
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact phase_difference_square_bound k x y
  refine ⟨(memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 hInt,?_⟩
  exact (integral_mono hInt hR.1 (fun k=>phase_difference_square_bound k x y)).trans (by linarith [hR.2])

end
end ScottActual
#print axioms ScottActual.phase_difference_le
#print axioms ScottActual.ambientBase_memLp
#print axioms ScottActual.ambientBase_square_bound
#print axioms ScottActual.ambientDiff_memLp_bound
