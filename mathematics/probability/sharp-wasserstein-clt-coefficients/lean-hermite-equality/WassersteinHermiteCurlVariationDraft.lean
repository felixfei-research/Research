import WassersteinHermiteVariationDraft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def dir (f : E → ℝ) (v : E) (x : E) : ℝ := fderiv ℝ f x v

def SmoothTest (φ : E → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) φ ∧ HasCompactSupport φ

def ZeroWeightedDivergence (μ : Measure E) (W : E → E) : Prop :=
  ∀ φ : E → ℝ, SmoothTest φ → (∫ x, fderiv ℝ φ x (W x) ∂μ)=0

def rotateGradient (ρ : E → ℝ≥0) (χ : E → ℝ) (u v : E) (x : E) : E :=
  ((ρ x : ℝ)⁻¹) • (dir χ v x • u-dir χ u x • v)

theorem smooth_direction (φ : E → ℝ) (h : SmoothTest φ) (v : E) :
    SmoothTest (dir φ v) := by
  refine ⟨?_,h.2.fderiv_apply ℝ v⟩
  exact h.1.contDiff_fderiv_apply (by simp) |>.comp (contDiff_id.prodMk contDiff_const)

theorem smooth_direction_comm (φ : E → ℝ) (h : SmoothTest φ) (u v x : E) :
    dir (dir φ u) v x=dir (dir φ v) u x := by
  have hd := (h.1.fderiv_right (m:=1) (by exact WithTop.coe_le_coe.mpr (by simp))).differentiable (by norm_num) x
  have hd2 (w z : E) : dir (dir φ w) z x=fderiv ℝ (fderiv ℝ φ) x z w := by
    unfold dir
    rw [fderiv_clm_apply hd (differentiableAt_const w),  ]
    have hz : fderiv ℝ (fun _ : E => w) x = 0 := (hasFDerivAt_const w x).fderiv
    rw [hz, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  rw [hd2,hd2]
  exact (h.1.contDiffAt.isSymmSndFDerivAt (by simpa [minSmoothness] using (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top)))).eq v u

theorem rotateGradient_continuous (ρ : E → ℝ≥0) (hρ : Continuous ρ)
    (hp : ∀ x, 0<ρ x) {χ : E → ℝ} (h : SmoothTest χ) (u v : E) :
    Continuous (rotateGradient ρ χ u v) :=
  ((NNReal.continuous_coe.comp hρ).inv₀ (fun x=> by change (ρ x:ℝ)≠0; exact_mod_cast (hp x).ne')).smul
    (((smooth_direction χ h v).1.continuous.smul continuous_const).sub
      ((smooth_direction χ h u).1.continuous.smul continuous_const))

theorem rotateGradient_compact_support (ρ : E → ℝ≥0)
    {χ : E → ℝ} (h : SmoothTest χ) (u v : E) :
    HasCompactSupport (rotateGradient ρ χ u v) := by
  have hu : HasCompactSupport (dir χ v • (fun _ : E=>u)) := (smooth_direction χ h v).2.smul_right
  have hv : HasCompactSupport (dir χ u • (fun _ : E=>v)) := (smooth_direction χ h u).2.smul_right
  exact (hu.sub hv).smul_left

variable [FiniteDimensional ℝ E] (ν : Measure E) [Measure.IsAddHaarMeasure ν]

theorem smooth_direction_integral_by_parts
    (φ χ : E → ℝ) (hφ : SmoothTest φ) (hχ : SmoothTest χ) (v : E) :
    (∫ x, φ x*dir χ v x ∂ν) = -∫ x, dir φ v x*χ x ∂ν := by
  have hφ' := smooth_direction φ hφ v
  have hχ' := smooth_direction χ hχ v
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hφ'.1.continuous.mul hχ.1.continuous).integrable_of_hasCompactSupport
      (hφ'.2.mul_right))
    ((hφ.1.continuous.mul hχ'.1.continuous).integrable_of_hasCompactSupport
      (hφ.2.mul_right))
    ((hφ.1.continuous.mul hχ.1.continuous).integrable_of_hasCompactSupport
      (hφ.2.mul_right))
    (hφ.1.differentiable (by simp)) (hχ.1.differentiable (by simp))

set_option maxHeartbeats 1400000 in
theorem rotateGradient_zero_weighted_divergence
    (ρ : E → ℝ≥0) (hρ : Continuous ρ) (hp : ∀ x, 0<ρ x)
    {χ : E → ℝ} (hχ : SmoothTest χ) (u v : E) :
    ZeroWeightedDivergence (ν.withDensity fun x => ρ x) (rotateGradient ρ χ u v) := by
  intro φ hφ
  rw [integral_withDensity_eq_integral_smul hρ.measurable]
  have hX : (fun x=>ρ x • fderiv ℝ φ x (rotateGradient ρ χ u v x)) =
      (fun x=>dir φ u x*dir χ v x-dir φ v x*dir χ u x) := by
    funext x
    change (ρ x : ℝ)*fderiv ℝ φ x (rotateGradient ρ χ u v x)=_
    simp only [rotateGradient,map_smul,map_sub,smul_eq_mul,dir]
    rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (hp x).ne'),one_mul]
    ring
  rw [hX,integral_sub]
  · rw [smooth_direction_integral_by_parts ν _ _ (smooth_direction φ hφ u) hχ v,
      smooth_direction_integral_by_parts ν _ _ (smooth_direction φ hφ v) hχ u]
    simp_rw [smooth_direction_comm φ hφ u v]
    ring
  · exact ((smooth_direction φ hφ u).1.continuous.mul (smooth_direction χ hχ v).1.continuous)
      |>.integrable_of_hasCompactSupport ((smooth_direction φ hφ u).2.mul_right)
  · exact ((smooth_direction φ hφ v).1.continuous.mul (smooth_direction χ hχ u).1.continuous)
      |>.integrable_of_hasCompactSupport ((smooth_direction φ hφ v).2.mul_right)

#print axioms rotateGradient_zero_weighted_divergence
end WassersteinHermite
