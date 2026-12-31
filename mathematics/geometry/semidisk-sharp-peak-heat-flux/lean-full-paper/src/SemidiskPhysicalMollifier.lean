import SemidiskGroundWeakPDE
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff Convolution
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def mollBump (ε:ℝ) (hε:0<ε) : ContDiffBump (0:Point) :=
  ⟨ε/2,ε,by positivity,by linarith⟩
def mollKernel (ε:ℝ) (hε:0<ε) : Point→ℝ := (mollBump ε hε).normed volume
def smoothConvolution (K f:Point→ℝ) : Point→ℝ := f ⋆[lsmul ℝ ℝ,volume] K
def mollify (ε:ℝ) (hε:0<ε) (f:Point→ℝ) : Point→ℝ := smoothConvolution (mollKernel ε hε) f

theorem mollKernel_smooth (ε:ℝ) (hε:0<ε) : ContDiff ℝ ∞ (mollKernel ε hε) := (mollBump ε hε).contDiff_normed
theorem mollKernel_compact (ε:ℝ) (hε:0<ε) : HasCompactSupport (mollKernel ε hε) := (mollBump ε hε).hasCompactSupport_normed
theorem mollKernel_nonneg (ε:ℝ) (hε:0<ε) (z:Point) : 0≤mollKernel ε hε z := (mollBump ε hε).nonneg_normed z
theorem mollKernel_integral (ε:ℝ) (hε:0<ε) : (∫ z,mollKernel ε hε z)=1 := (mollBump ε hε).integral_normed
theorem mollKernel_tsupport (ε:ℝ) (hε:0<ε) : tsupport (mollKernel ε hε)⊆closedBall 0 ε := by
  apply closure_minimal _ isClosed_closedBall
  rw [mollKernel,ContDiffBump.support_normed_eq]
  exact ball_subset_closedBall

theorem smoothConvolution_apply (K f:Point→ℝ) (x:Point) : smoothConvolution K f x=∫ y,f y*K (x-y) := rfl

theorem smoothConvolution_smooth {K f:Point→ℝ} (hK:ContDiff ℝ ∞ K) (hc:HasCompactSupport K)
    (hf:LocallyIntegrable f volume) : ContDiff ℝ ∞ (smoothConvolution K f) :=
  hc.contDiff_convolution_right _ hf hK

theorem smoothConvolution_partial {K f:Point→ℝ} (hK:ContDiff ℝ ∞ K) (hc:HasCompactSupport K)
    (hf:LocallyIntegrable f volume) (x:Point) (v:Point) :
    fderiv ℝ (smoothConvolution K f) x v=∫ y,f y*fderiv ℝ K (x-y) v := by
  rw [smoothConvolution,(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf (hK.of_le (by simp)) x).fderiv]
  rw [convolution_precompR_apply _ hf (hc.fderiv ℝ) ((hK.of_le (by simp):ContDiff ℝ 1 K).continuous_fderiv le_rfl)]
  rfl

theorem smoothConvolution_lap {K f:Point→ℝ} (hK:ContDiff ℝ ∞ K) (hc:HasCompactSupport K)
    (hf:LocallyIntegrable f volume) (x:Point) :
    planarLaplacian (smoothConvolution K f) x=∫ y,f y*planarLaplacian K (x-y) := by
  unfold planarLaplacian
  have he(i:Fin 2):(fun z=>fderiv ℝ (smoothConvolution K f) z (axis i))=
    smoothConvolution (fun z=>fderiv ℝ K z (axis i)) f := by
    funext z
    exact smoothConvolution_partial hK hc hf z (axis i)
  simp_rw [he]
  have hi(i:Fin 2):fderiv ℝ (smoothConvolution (fun z=>fderiv ℝ K z (axis i)) f) x (axis i)=
      ∫ y,f y*fderiv ℝ (fun z=>fderiv ℝ K z (axis i)) (x-y) (axis i) :=
    smoothConvolution_partial (contDiff_partial hK i) (hc.fderiv_apply ℝ (axis i)) hf x (axis i)
  simp_rw [hi]
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum]
  intro i hi
  have H:=((hc.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis i)).convolutionExists_right (lsmul ℝ ℝ) hf (contDiff_partial (contDiff_partial hK i) i).continuous x
  exact H

theorem reflect_test_smooth {K:Point→ℝ} (hK:ContDiff ℝ ∞ K) (x:Point) :
    ContDiff ℝ ∞ (fun y=>K (x-y)) := hK.comp (by fun_prop)

theorem reflect_test_support {K:Point→ℝ} (hc:HasCompactSupport K) (x:Point) :
    HasCompactSupport (fun y=>K (x-y)) := by
  have H : IsCompact ((fun y:Point=>x-y) '' tsupport K) := hc.image (by fun_prop)
  apply H.of_isClosed_subset isClosed_closure
  apply closure_minimal _ H.isClosed
  intro y hy
  refine ⟨x-y,subset_tsupport K hy,?_⟩
  abel

theorem reflect_test_partial {K:Point→ℝ} (hK:ContDiff ℝ ∞ K) (x y v:Point) :
    fderiv ℝ (fun t=>K (x-t)) y v= - fderiv ℝ K (x-y) v := by
  have H:=((hK.differentiable (by simp) (x-y)).hasFDerivAt.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).fderiv
  change fderiv ℝ (K ∘ fun t=>x-t) y v=_
  rw [H]
  simp

theorem reflect_test_lap {K:Point→ℝ} (hK:ContDiff ℝ ∞ K) (x y:Point) :
    planarLaplacian (fun t=>K (x-t)) y=planarLaplacian K (x-y) := by
  unfold planarLaplacian
  apply Finset.sum_congr rfl
  intro i hi
  have H:(fun z=>fderiv ℝ (fun t=>K (x-t)) z (axis i))=fun z=>-fderiv ℝ K (x-z) (axis i) :=
    funext (fun z=>reflect_test_partial hK x z (axis i))
  rw [H]
  change fderiv ℝ (-(fun z=>fderiv ℝ K (x-z) (axis i))) y (axis i)=_
  rw [fderiv_neg]
  change -fderiv ℝ (fun z=>fderiv ℝ K (x-z) (axis i)) y (axis i)=_
  rw [reflect_test_partial (contDiff_partial hK i) x y (axis i),neg_neg]

theorem reflect_test_tsupport {K:Point→ℝ} {ε:ℝ} (hK:tsupport K⊆closedBall 0 ε)
    (x:Point) : tsupport (fun y=>K (x-y))⊆closedBall x ε := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have h:=hK (subset_tsupport K hy)
  rw [mem_closedBall,dist_zero_right] at h
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  exact h

#print axioms smoothConvolution_partial
#print axioms smoothConvolution_lap
#print axioms reflect_test_lap
#print axioms reflect_test_tsupport
end SemidiskPhysical
