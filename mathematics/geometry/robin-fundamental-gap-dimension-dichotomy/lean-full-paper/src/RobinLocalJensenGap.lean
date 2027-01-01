import RobinLocalTranslationIntegral
import RobinLocalMollifyStrong
noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 3000000
theorem robin_local_mollify_gap_point (K : Region dim)
    {ε : ℝ} (hε : 0<ε) {y : (Point dim)} (hy : closedBall y ε⊆K.carrier)
    {u : (Point dim)→ℝ} (hu : Continuous u) :
    (u y-robinMollify dim ε hε ((K.carrier).indicator u) y)^2 ≤
      ∫ t,robinMollKernel dim ε hε t*(u y-u (y-t))^2 := by
  let D:=K.carrier
  let k:=robinMollKernel dim ε hε
  let f:=D.indicator u
  let g:=D.indicator (fun z=>u y-u z)
  have hf:MemLp f 2 volume:=robin_indicator_memLp K (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hu)
  have hg:MemLp g 2 volume:=robin_indicator_memLp K (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (continuous_const.sub hu))
  have hk:Integrable k:=(robinMollBump dim ε hε).integrable_normed
  have hi : ∀ t, k t≠0→y-t∈D := by
    intro t ht
    have H:=robin_moll_kernel_support dim ε hε ht
    apply hy
    rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg]
    simpa [mem_ball,dist_zero_right] using le_of_lt (show dist t 0<ε from H)
  have H1 : (fun t=>k t*g (y-t))=fun t=>u y*k t-k t*f (y-t) := by
    funext t
    by_cases ht:k t=0
    · simp [ht]
    · dsimp only [g,f]; rw [indicator_of_mem (hi t ht),indicator_of_mem (hi t ht)];ring
  have H2 : (fun t=>k t*(g (y-t))^2)=fun t=>k t*(u y-u (y-t))^2 := by
    funext t
    by_cases ht:k t=0
    · simp [ht]
    · dsimp only [g]; rw [indicator_of_mem (hi t ht)]
  have H:=robin_mollifier_jensen dim ε hε g hg y
  change (∫ t,k t*g (y-t))^2≤∫ t,k t*(g (y-t))^2 at H
  rw [H1,H2,integral_sub (hk.const_mul _) (robin_mollify_integrand dim ε hε f
    (hf.locallyIntegrable (by norm_num)) y),integral_const_mul,robin_moll_kernel_integral dim ε hε,mul_one] at H
  exact H
#print axioms robin_local_mollify_gap_point
end RobinFull
