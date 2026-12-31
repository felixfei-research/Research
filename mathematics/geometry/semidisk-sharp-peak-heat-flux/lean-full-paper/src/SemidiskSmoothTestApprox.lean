import SemidiskMollifyEnergy
import SemidiskMollSupport
import Mathlib.Topology.ContinuousMap.CompactlySupported
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff Convolution
namespace SemidiskPhysical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem smooth_test_approx (f:CompactlySupportedContinuousMap Point ℝ) {η:ℝ} (hη:0<η) :
    ∃ g:Point→ℝ,ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x,|g x-f x|≤η := by
  have hu:UniformContinuous (f:Point→ℝ):=CompactlySupportedContinuousMapClass.uniformContinuous f
  obtain ⟨δ,hδ,hδB⟩:=Metric.uniformContinuous_iff.mp hu η hη
  let ε:=δ/2
  have hε:0<ε:=by dsimp [ε];positivity
  let g:=mollify ε hε f
  have hI:Integrable (f:Point→ℝ):=f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg:ContDiff ℝ ∞ g:=smoothConvolution_smooth (mollKernel_smooth ε hε) (mollKernel_compact ε hε) hI.locallyIntegrable
  have hc:HasCompactSupport g:=HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ) f.hasCompactSupport (mollKernel_compact ε hε)
  refine ⟨g,hg,hc,fun x=>?_⟩
  let k:=mollKernel ε hε
  have hK:Integrable k:=(mollBump ε hε).integrable_normed
  have hF:Integrable (fun y=>k y*f (x-y)) := mollify_integrand ε hε f hI.locallyIntegrable x
  have hFx:Integrable (fun y=>k y*f x):=hK.mul_const _
  have hsub:g x-f x=∫ y,k y*(f (x-y)-f x) := by
    rw [show g x=mollify ε hε f x from rfl,mollify_flip]
    simp_rw [mul_sub]
    rw [integral_sub hF hFx,integral_mul_const,mollKernel_integral ε hε,one_mul]
    rfl
  rw [hsub]
  have hnorm:|∫ y,k y*(f (x-y)-f x)|≤∫ y,|k y*(f (x-y)-f x)| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y:Point=>k y*(f (x-y)-f x))
  apply hnorm.trans
  have hh:Integrable (fun y=>|k y*(f (x-y)-f x)|) := by
    have H:Integrable (fun y=>k y*(f (x-y)-f x)) := by simp_rw [mul_sub];exact hF.sub hFx
    exact H.abs
  have HB : (∫ y,|k y*(f (x-y)-f x)|)≤∫ y,k y*η := by
    apply integral_mono hh (hK.mul_const _)
    intro y
    by_cases hy:k y=0
    · simp [hy]
    · have hs:‖y‖<ε := by
        have hh:=mollKernel_support ε hε hy
        rw [mem_ball,dist_zero_right] at hh;exact hh
      have hy':dist (x-y) x<δ := by
        rw [dist_eq_norm,show x-y-x= -y by abel,norm_neg]
        dsimp [ε] at hs
        linarith
      have H:=hδB hy'
      rw [Real.dist_eq] at H
      change |k y * (f (x-y)-f x)|≤k y*η
      rw [abs_mul,abs_of_nonneg (mollKernel_nonneg ε hε y)]
      exact mul_le_mul_of_nonneg_left H.le (mollKernel_nonneg ε hε y)
  exact HB.trans_eq (by rw [integral_mul_const,mollKernel_integral ε hε,one_mul])

#print axioms smooth_test_approx
end SemidiskPhysical
