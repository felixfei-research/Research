import GWNoACHyperbolicArea
import Mathlib.Analysis.Calculus.Deriv.Mul

open scoped ENNReal
open Set MeasureTheory
noncomputable section
namespace GWNoAC

def dilateP (k : ℝ) (hk : 0<k) (z : Upper) : Upper := ⟨(k:ℂ)*z.val,by
  change 0<((k:ℂ)*z.val).im
  simpa [Complex.mul_im] using mul_pos hk z.property⟩

def dilateU (k : ℝ) (hk : 0<k) : Upper ≃ᵐ Upper where
  toFun := dilateP k hk
  invFun := dilateP k⁻¹ (inv_pos.mpr hk)
  left_inv z := by
    apply Subtype.ext
    change ((k⁻¹:ℝ):ℂ)*((k:ℂ)*z.val)=z.val
    rw [←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ hk.ne',Complex.ofReal_one,one_mul]
  right_inv z := by
    apply Subtype.ext
    change (k:ℂ)*(((k⁻¹:ℝ):ℂ)*z.val)=z.val
    rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hk.ne',Complex.ofReal_one,one_mul]
  measurable_toFun := (measurable_const.mul measurable_subtype_coe).subtype_mk
  measurable_invFun := (measurable_const.mul measurable_subtype_coe).subtype_mk

theorem dilate_area (k : ℝ) (hk : 0<k) : MeasurePreserving (dilateU k hk) hyperbolicArea hyperbolicArea := by
  apply preserve_area_of_derivative (dilateU k hk) (fun z : ℂ => (k:ℂ)*z) (fun _=>cmulFDeriv (k:ℂ))
  · intros; rfl
  · intro z _
    have h : HasDerivAt (fun w : ℂ => (k:ℂ)*w) (k:ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (k:ℂ)
    exact h.hasFDerivAt.restrictScalars ℝ
  · intro z hz
    have hz0 : 0<z.im := hz
    rw [cmul_real_det,abs_of_nonneg (Complex.normSq_nonneg _),hyperbolicDensity,hyperbolicDensity,
      Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hk.ne',hz0.ne'] <;> ring

#print axioms dilate_area
end GWNoAC
