import LondonActualGroundEscape
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_affine_closed_ball {R t:ℝ}(ht:0≤t)(ht1:t≤1)(x y:E)
    (hx:x∈closedBall (0:E) R)(hy:y∈closedBall (0:E) R):
    (1-t)•x+t•y∈closedBall (0:E) R:=by
  have hx0:‖x‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hx
  have hy0:‖y‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hy
  rw [mem_closedBall,dist_zero_right]
  calc
    _≤‖(1-t)•x‖+‖t•y‖:=norm_add_le _ _
    _=(1-t)*‖x‖+t*‖y‖:=by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht1),abs_of_nonneg ht]
    _≤(1-t)*R+t*R:=add_le_add (mul_le_mul_of_nonneg_left hx0 (sub_nonneg.mpr ht1)) (mul_le_mul_of_nonneg_left hy0 ht)
    _=R:=by ring

/-- Actual affine Haar-volume Jacobian bound on a convex ball. -/
lemma london_ball_affine_integral (hDim:Module.finrank ℝ E=3)(G:E→ℝ)(hG:Continuous G)
    (hG0:∀x,0≤G x){R t:ℝ}(ht:0≤t)(ht2:t≤1/2)
    (y:E)(hy:y∈closedBall (0:E) R):
    (∫x in closedBall (0:E) R,G ((1-t)•x+t•y) ∂μ)≤8*(∫x in closedBall (0:E) R,G x ∂μ):=by
  let B:=closedBall (0:E) R
  let H:=B.indicator G
  let K:=fun z:E=>H (z+t•y)
  have hGi:IntegrableOn G B μ:=hG.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hHi:Integrable H μ:=(integrable_indicator_iff measurableSet_closedBall).2 hGi
  have hKi:Integrable K μ:=hHi.comp_add_right _
  have hA:0<1-t:=by linarith
  have hComp:Integrable (fun x:E=>K ((1-t)•x)) μ:=hKi.comp_smul hA.ne'
  have hEq:(∫x in B,G ((1-t)•x+t•y) ∂μ)=∫x in B,K ((1-t)•x) ∂μ:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=μ) (show MeasurableSet B from measurableSet_closedBall)] with x hx
    unfold K H
    rw [indicator_of_mem (london_affine_closed_ball ht (by linarith) x y hx hy)]
  rw [hEq]
  have hN:∀x:E,0≤K ((1-t)•x):=fun x=>indicator_nonneg (fun _ _=>hG0 _) _
  have hB:=integral_mono_measure (Measure.restrict_le_self (s:=B)) (Eventually.of_forall hN) hComp
  have HI:(∫x:E,K ((1-t)•x) ∂μ)=((1-t)^3)⁻¹ * (∫x in B,G x ∂μ):=by
    rw [Measure.integral_comp_smul_of_nonneg μ K (1-t) (hR:=hA.le),hDim,smul_eq_mul]
    unfold K
    rw [integral_add_right_eq_self,integral_indicator measurableSet_closedBall]
  have hPow:1/8≤(1-t)^3:=by
    have H:=pow_le_pow_left₀ (by norm_num : 0≤(1/2:ℝ)) (show (1/2:ℝ)≤1-t by linarith) 3
    norm_num at H ⊢
    exact H
  have hInv:((1-t)^3)⁻¹≤8:=by
    rw [←one_div];exact (div_le_iff₀ (pow_pos hA _)).2 (by linarith)
  rw [HI] at hB
  have hInt0:0≤∫x in B,G x ∂μ:=integral_nonneg hG0
  exact hB.trans (mul_le_mul_of_nonneg_right hInv hInt0)

/-- The genuine one-dimensional fundamental theorem and Cauchy–Schwarz
along a chord of the ball. -/
lemma london_ball_chord_bound (g:E→ℝ)(hg:ContDiff ℝ 1 g)
    {R:ℝ}(hR:0≤R)(x y:E)(hx:x∈closedBall (0:E) R)(hy:y∈closedBall (0:E) R):
    (g y-g x)^2≤4*R^2*(∫t in Icc (0:ℝ) 1,‖londonAtomicGradient g ((1-t)•x+t•y)‖^2):=by
  let V:=londonAtomicGradient g
  let p:=fun t:ℝ=>(1-t)•x+t•y
  let a:=fun t:ℝ=>inner ℝ (V (p t)) (y-x)
  have hp:Continuous p:=by unfold p;fun_prop
  have ha:Continuous a:=((london_atomic_gradient_actual g hg).1.comp hp).inner continuous_const
  have hd:∀t:ℝ,HasDerivAt (fun t:ℝ=>g (p t)) (a t) t:=by
    intro t
    have H:HasDerivAt p (y-x) t:=by
      convert (((hasDerivAt_id t).const_sub 1).smul_const x).add ((hasDerivAt_id t).smul_const y) using 1
      simp
      abel
    convert ((london_atomic_gradient_actual g hg).2 (p t)).comp_hasDerivAt t H using 1
  have hFTC:(∫t in Icc (0:ℝ) 1,a t)=g y-g x:=by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (ha.intervalIntegrable _ _)]
    simp [p]
  let ν:=volume.restrict (Icc (0:ℝ) 1)
  have hLp:MemLp a 2 ν:=(memLp_two_iff_integrable_sq ha.aestronglyMeasurable).2 (ha.pow 2).integrableOn_Icc
  have hOne:MemLp (fun _:ℝ=>(1:ℝ)) 2 ν:=memLp_const 1
  have hC:=actual_london_integral_square_CS ν a (fun _=>(1:ℝ)) hLp hOne
  have hMass: (∫_:ℝ,(1:ℝ)^2 ∂ν)=1:=by simp [ν,integral_const,Measure.real_def,Real.volume_Icc]
  simp only [mul_one] at hC
  rw [hMass,mul_one] at hC
  change (∫t in Icc (0:ℝ) 1,a t)^2≤_ at hC
  rw [hFTC] at hC
  have hx0:‖x‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hx
  have hy0:‖y‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hy
  have hdN:‖y-x‖≤2*R:=(norm_sub_le _ _).trans (by linarith)
  have hPoint:∀t:ℝ,(a t)^2≤4*R^2*‖V (p t)‖^2:=by
    intro t
    have HH:=abs_real_inner_le_norm (V (p t)) (y-x)
    have HX:=HH.trans (mul_le_mul_of_nonneg_left hdN (norm_nonneg _))
    have HS:=pow_le_pow_left₀ (abs_nonneg _) HX 2
    unfold a
    rw [sq_abs,mul_pow] at HS
    nlinarith only [HS]
  have hi1:Integrable (fun t:ℝ=>(a t)^2) ν:=(ha.pow 2).integrableOn_Icc
  have hi2:Integrable (fun t:ℝ=>4*R^2*‖V (p t)‖^2) ν:=(continuous_const.mul (((london_atomic_gradient_actual g hg).1.comp hp).norm.pow 2)).integrableOn_Icc
  have H:=integral_mono hi1 hi2 hPoint
  rw [integral_const_mul] at H
  exact hC.trans H

#print axioms london_ball_affine_integral
#print axioms london_ball_chord_bound
end
end LondonLower
