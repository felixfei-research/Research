import OseenActualPhysicalSecondVariation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
noncomputable section
namespace OseenStability
abbrev L2 := MeasureTheory.Lp ℝ 2 (volume:Measure V)
def L2mem (f:V→ℝ):Prop := MemLp f 2 volume
def asL2 (f:V→ℝ) (hf:L2mem f):L2 := hf.toLp f

theorem l2_sq_integral (f:V→ℝ) (hf:L2mem f) :
    ‖asL2 f hf‖^2=∫ x,(f x)^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  change (asL2 f hf x)*asL2 f hf x=(f x)^2
  rw [show asL2 f hf x=f x from hx]
  ring

theorem mem_l2_cont_compact (f:V→ℝ) (hc:Continuous f) (hs:HasCompactSupport f):L2mem f := by
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    ((hc.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two] using HasCompactSupport.mul_right (f':=f) hs))

theorem l2_diff_sq (f g:V→ℝ) (hf:L2mem f) (hg:L2mem g) :
    ‖asL2 f hf-asL2 g hg‖^2=∫ x,(f x-g x)^2 := by
  unfold asL2
  rw [←MemLp.toLp_sub hf hg]
  exact l2_sq_integral _ (hf.sub hg)

theorem l2_congr_ae (f g:V→ℝ) (hf:L2mem f) (hg:L2mem g) (he:f=ᵐ[volume]g) :
    asL2 f hf=asL2 g hg := by
  apply Lp.ext
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp,he] with x hx hy hz
  exact hx.trans (hz.trans hy.symm)

theorem l2_mul_bounded (f g:V→ℝ) (hf:L2mem f) (hg:AEStronglyMeasurable g volume)
    (C:ℝ) (hC:0≤C) (hb:∀ᵐ x ∂volume,‖g x‖≤C) : L2mem (fun x=>g x*f x) :=
  hf.of_le_mul (hg.mul hf.1) (by
    filter_upwards [hb] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem l2_mul_bounded_norm (f g:V→ℝ) (hf:L2mem f) (hg:AEStronglyMeasurable g volume)
    (C:ℝ) (hC:0≤C) (hb:∀ᵐ x ∂volume,‖g x‖≤C) :
    ‖asL2 (fun x=>g x*f x) (l2_mul_bounded f g hf hg C hC hb)‖≤C*‖asL2 f hf‖ := by
  have hm:=l2_mul_bounded f g hf hg C hC hb
  have hs : (∫ x,(g x*f x)^2)≤C^2*(∫ x,(f x)^2) := by
    rw [←integral_const_mul]
    apply integral_mono_ae hm.integrable_sq (hf.integrable_sq.const_mul _)
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs] at hx
    have hgg : (g x)^2≤C^2 := by
      exact (sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hx))
    nlinarith only [mul_le_mul_of_nonneg_right hgg (sq_nonneg (f x))]
  rw [←l2_sq_integral _ hm,←l2_sq_integral _ hf] at hs
  nlinarith only [hs,norm_nonneg (asL2 (fun x=>g x*f x) hm),mul_nonneg hC (norm_nonneg (asL2 f hf))]

#print axioms l2_sq_integral
#print axioms l2_mul_bounded_norm
end OseenStability
