import SteklovLocalTranslationIntegral
noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace SharpSteklov
set_option maxHeartbeats 3000000
theorem steklov_local_mollify_gap_point (K : DiameterAlignedBody)
    {ε : ℝ} (hε : 0<ε) {y : Plane} (hy : closedBall y ε⊆interior K.carrier)
    {u : Plane→ℝ} (hu : Continuous u) :
    (u y-steklovMollify ε hε ((interior K.carrier).indicator u) y)^2 ≤
      ∫ t,steklovMollKernel ε hε t*(u y-u (y-t))^2 := by
  let D:=interior K.carrier
  let k:=steklovMollKernel ε hε
  let f:=D.indicator u
  let g:=D.indicator (fun z=>u y-u z)
  have hf:MemLp f 2 volume:=steklov_indicator_memLp K (steklov_bulk_cont_memLp K hu)
  have hg:MemLp g 2 volume:=steklov_indicator_memLp K (steklov_bulk_cont_memLp K (continuous_const.sub hu))
  have hk:Integrable k:=(steklovMollBump ε hε).integrable_normed
  have hi : ∀ t, k t≠0→y-t∈D := by
    intro t ht
    have H:=steklov_moll_kernel_support ε hε ht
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
  have H:=steklov_mollifier_jensen ε hε g hg y
  change (∫ t,k t*g (y-t))^2≤∫ t,k t*(g (y-t))^2 at H
  rw [H1,H2,integral_sub (hk.const_mul _) (steklov_mollify_integrand ε hε f
    (hf.locallyIntegrable (by norm_num)) y),integral_const_mul,steklov_moll_kernel_integral ε hε,mul_one] at H
  exact H
#print axioms steklov_local_mollify_gap_point
end SharpSteklov
