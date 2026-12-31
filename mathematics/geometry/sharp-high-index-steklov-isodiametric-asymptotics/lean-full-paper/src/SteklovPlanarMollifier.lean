import SteklovGraphDilationApprox
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace SharpSteklov

def steklovMollBump (ε : ℝ) (hε : 0<ε) : ContDiffBump (0:Plane) :=
  ⟨ε/2,ε,by positivity,by linarith⟩
def steklovMollKernel (ε : ℝ) (hε : 0<ε) : Plane→ℝ :=
  (steklovMollBump ε hε).normed volume
def steklovMollify (ε : ℝ) (hε : 0<ε) (f : Plane→ℝ) : Plane→ℝ :=
  steklovMollKernel ε hε ⋆[lsmul ℝ ℝ,volume] f

theorem steklov_moll_kernel_smooth (ε : ℝ) (hε : 0<ε) :
    ContDiff ℝ ∞ (steklovMollKernel ε hε) := (steklovMollBump ε hε).contDiff_normed

theorem steklov_moll_kernel_compact (ε : ℝ) (hε : 0<ε) :
    HasCompactSupport (steklovMollKernel ε hε) := (steklovMollBump ε hε).hasCompactSupport_normed

theorem steklov_moll_kernel_nonneg (ε : ℝ) (hε : 0<ε) (z : Plane) :
    0≤steklovMollKernel ε hε z := (steklovMollBump ε hε).nonneg_normed z

theorem steklov_moll_kernel_integral (ε : ℝ) (hε : 0<ε) :
    (∫ z,steklovMollKernel ε hε z)=1 := (steklovMollBump ε hε).integral_normed

theorem steklov_moll_kernel_support (ε : ℝ) (hε : 0<ε) :
    Function.support (steklovMollKernel ε hε) ⊆ ball 0 ε := by
  rw [steklovMollKernel,ContDiffBump.support_normed_eq]
  exact subset_rfl

theorem steklov_moll_kernel_tsupport (ε : ℝ) (hε : 0<ε) :
    tsupport (steklovMollKernel ε hε) ⊆ closedBall 0 ε :=
  closure_minimal ((steklov_moll_kernel_support ε hε).trans ball_subset_closedBall) isClosed_closedBall

theorem steklov_mollify_smooth (ε : ℝ) (hε : 0<ε) (f : Plane→ℝ)
    (hf : MemLp f 2 volume) : ContDiff ℝ ∞ (steklovMollify ε hε f) :=
  (steklov_moll_kernel_compact ε hε).contDiff_convolution_left _
    (steklov_moll_kernel_smooth ε hε) (hf.locallyIntegrable (by norm_num))

theorem steklov_mollify_integrand (ε : ℝ) (hε : 0<ε) (f : Plane→ℝ)
    (hf : LocallyIntegrable f volume) (x : Plane) :
    Integrable (fun t=>steklovMollKernel ε hε t*f (x-t)) := by
  have H : ConvolutionExistsAt (steklovMollKernel ε hε) f x (lsmul ℝ ℝ) volume :=
    (steklov_moll_kernel_compact ε hε).convolutionExists_left _
      (steklov_moll_kernel_smooth ε hε).continuous hf x
  exact H

theorem steklov_mollify_reverse (ε : ℝ) (hε : 0<ε) (f : Plane→ℝ) (x : Plane) :
    steklovMollify ε hε f x=∫ y,steklovMollKernel ε hε (x-y)*f y := by
  rw [steklovMollify,convolution_eq_swap]
  rfl

#print axioms steklov_moll_kernel_support
#print axioms steklov_moll_kernel_tsupport
#print axioms steklov_mollify_smooth
#print axioms steklov_mollify_reverse
end SharpSteklov
