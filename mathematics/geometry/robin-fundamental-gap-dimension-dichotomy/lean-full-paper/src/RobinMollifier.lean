import RobinActualGraphInjective
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace RobinFull
variable (dim : ℕ)

def robinMollBump (ε : ℝ) (hε : 0<ε) : ContDiffBump (0:(Point dim)) :=
  ⟨ε/2,ε,by positivity,by linarith⟩
def robinMollKernel (ε : ℝ) (hε : 0<ε) : (Point dim)→ℝ :=
  (robinMollBump dim ε hε).normed volume
def robinMollify (ε : ℝ) (hε : 0<ε) (f : (Point dim)→ℝ) : (Point dim)→ℝ :=
  robinMollKernel dim ε hε ⋆[lsmul ℝ ℝ,volume] f

theorem robin_moll_kernel_smooth (ε : ℝ) (hε : 0<ε) :
    ContDiff ℝ ∞ (robinMollKernel dim ε hε) := (robinMollBump dim ε hε).contDiff_normed

theorem robin_moll_kernel_compact (ε : ℝ) (hε : 0<ε) :
    HasCompactSupport (robinMollKernel dim ε hε) := (robinMollBump dim ε hε).hasCompactSupport_normed

theorem robin_moll_kernel_nonneg (ε : ℝ) (hε : 0<ε) (z : (Point dim)) :
    0≤robinMollKernel dim ε hε z := (robinMollBump dim ε hε).nonneg_normed z

theorem robin_moll_kernel_integral (ε : ℝ) (hε : 0<ε) :
    (∫ z,robinMollKernel dim ε hε z)=1 := (robinMollBump dim ε hε).integral_normed

theorem robin_moll_kernel_support (ε : ℝ) (hε : 0<ε) :
    Function.support (robinMollKernel dim ε hε) ⊆ ball 0 ε := by
  rw [robinMollKernel,ContDiffBump.support_normed_eq]
  exact subset_rfl

theorem robin_moll_kernel_tsupport (ε : ℝ) (hε : 0<ε) :
    tsupport (robinMollKernel dim ε hε) ⊆ closedBall 0 ε :=
  closure_minimal ((robin_moll_kernel_support dim ε hε).trans ball_subset_closedBall) isClosed_closedBall

theorem robin_mollify_smooth (ε : ℝ) (hε : 0<ε) (f : (Point dim)→ℝ)
    (hf : MemLp f 2 volume) : ContDiff ℝ ∞ (robinMollify dim ε hε f) :=
  (robin_moll_kernel_compact dim ε hε).contDiff_convolution_left _
    (robin_moll_kernel_smooth dim ε hε) (hf.locallyIntegrable (by norm_num))

theorem robin_mollify_integrand (ε : ℝ) (hε : 0<ε) (f : (Point dim)→ℝ)
    (hf : LocallyIntegrable f volume) (x : (Point dim)) :
    Integrable (fun t=>robinMollKernel dim ε hε t*f (x-t)) := by
  have H : ConvolutionExistsAt (robinMollKernel dim ε hε) f x (lsmul ℝ ℝ) volume :=
    (robin_moll_kernel_compact dim ε hε).convolutionExists_left _
      (robin_moll_kernel_smooth dim ε hε).continuous hf x
  exact H

theorem robin_mollify_reverse (ε : ℝ) (hε : 0<ε) (f : (Point dim)→ℝ) (x : (Point dim)) :
    robinMollify dim ε hε f x=∫ y,robinMollKernel dim ε hε (x-y)*f y := by
  rw [robinMollify,convolution_eq_swap]
  rfl

#print axioms robin_moll_kernel_support
#print axioms robin_moll_kernel_tsupport
#print axioms robin_mollify_smooth
#print axioms robin_mollify_reverse
end RobinFull
