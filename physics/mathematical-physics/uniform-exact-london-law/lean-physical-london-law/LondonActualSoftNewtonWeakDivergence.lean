import LondonActualSoftNewtonDivergence

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

theorem actual_london_compact_scalar_integrable (f:E→ℝ)(hf:Continuous f)
    {R:ℝ}(hs:∀x,R≤‖x‖→f x=0):Integrable f μ:=by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) R)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra hn
  exact hx (hs x (lt_of_not_ge hn).le)

theorem actual_london_soft_newton_coordinate_ibp
    {δ:ℝ}(hd:0<δ)(y e:E)(U:E→ℝ)(V:E→E)
    (hU:Continuous U)(hV:Continuous V)(hD:∀x,HasFDerivAt U (innerSL ℝ (V x)) x)
    {R:ℝ}(hR:0<R)(hs:∀x,R≤‖x‖→U x=0):
    let A:=fun x=>inner ℝ e (londonSoftNewtonGradient δ x y)*inner ℝ e (V x)
    let B:=fun x=>U x*inner ℝ e (londonSoftCoordinateGrad δ y e x)
    Integrable A μ ∧ Integrable B μ ∧ (∫x,A x ∂μ)=-(∫x,B x ∂μ):=by
  let g:=fun x=>inner ℝ e (londonSoftNewtonGradient δ x y)
  let G:=londonSoftCoordinateGrad δ y e
  let A:=fun x=>g x*inner ℝ e (V x)
  let B:=fun x=>U x*inner ℝ e (G x)
  let P:=fun x=>g x*U x
  let J:=fun x=>g x • V x+U x • G x
  have hgF:Continuous (fun x=>londonSoftNewtonGradient δ x y):=by
    have H:=(actual_london_soft_newton_continuous hd y).2.neg
    convert H using 1
    funext x
    exact (actual_london_soft_gradient_antisymm δ x y).symm
  have hg:Continuous g:=(continuous_const.inner hgF)
  have hG:Continuous G:=actual_london_soft_coordinate_grad_continuous hd y e
  have hP:Continuous P:=hg.mul hU
  have hJ:Continuous J:=(hg.smul hV).add (hU.smul hG)
  have hPD(x:E):HasFDerivAt P (innerSL ℝ (J x)) x:=by
    have H:=(actual_london_soft_coordinate_derivative hd y e x).mul (hD x)
    convert H using 1
    ext v
    unfold J
    simp
    ring
  have hPS:∀x,R≤‖x‖→P x=0:=fun x hx=>by simp [P,hs x hx]
  obtain ⟨hJS,hJI,C,hC,hCB⟩:=actual_london_compact_test_gradient μ P J hJ hPD hR hPS
  have hPI:=actual_london_compact_scalar_integrable μ P hP hPS
  have hZero:=actual_london_compact_gradient_integral_zero μ P J hP hJ hPD hPI hJI hC hCB hJS
  obtain ⟨hVS,_,_,_,_⟩:=actual_london_compact_test_gradient μ U V hV hD hR hs
  have hAi:Integrable A μ:=actual_london_compact_scalar_integrable μ A (hg.mul (continuous_const.inner hV)) (R:=R+1)
    (fun x hx=>by simp [A,hVS x hx])
  have hBi:Integrable B μ:=actual_london_compact_scalar_integrable μ B (hU.mul (continuous_const.inner hG)) (R:=R)
    (fun x hx=>by simp [B,hs x hx])
  have hZ:(∫x,inner ℝ e (J x) ∂μ)=0:=by
    rw [show (fun x=>inner ℝ e (J x))=(fun x=>(innerSL ℝ e) (J x)) by rfl,ContinuousLinearMap.integral_comp_comm _ hJI,hZero]
    simp
  have hEq(x:E):inner ℝ e (J x)=A x+B x:=by
    unfold J A B
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  simp_rw [hEq] at hZ
  rw [integral_add hAi hBi] at hZ
  exact ⟨hAi,hBi,by linarith⟩

/-- Actual regularized point gradient paired with a genuine compact
C¹ test equals the integral of its explicit positive soft charge
density. Sum the actual 3 orthonormal coordinate IBPs. -/
theorem actual_london_soft_newton_weak_divergence
    (hDim:Module.finrank ℝ E=3){δ:ℝ}(hd:0<δ)(y:E)(U:E→ℝ)(V:E→E)
    (hU:Continuous U)(hV:Continuous V)(hD:∀x,HasFDerivAt U (innerSL ℝ (V x)) x)
    {R:ℝ}(hR:0<R)(hs:∀x,R≤‖x‖→U x=0):
    (∫x,inner ℝ (londonSoftNewtonGradient δ x y) (V x) ∂μ)=
      ∫x,londonSoftNewtonDensity δ y x*U x ∂μ:=by
  let b:=stdOrthonormalBasis ℝ E
  let I:=Fin (Module.finrank ℝ E)
  let A:=fun (i:I)(x:E)=>inner ℝ (b i) (londonSoftNewtonGradient δ x y)*inner ℝ (b i) (V x)
  let B:=fun (i:I)(x:E)=>U x*inner ℝ (b i) (londonSoftCoordinateGrad δ y (b i) x)
  have H(i:I):Integrable (A i) μ ∧ Integrable (B i) μ ∧ (∫x,A i x ∂μ)=-(∫x,B i x ∂μ):=
    actual_london_soft_newton_coordinate_ibp μ hd y (b i) U V hU hV hD hR hs
  have hA(x:E):(∑i:I,A i x)=inner ℝ (londonSoftNewtonGradient δ x y) (V x):=by
    unfold A
    simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner (londonSoftNewtonGradient δ x y) (V x)
  have hB(x:E):(∑i:I,B i x)=-londonSoftNewtonDensity δ y x*U x:=by
    unfold B
    rw [←Finset.mul_sum]
    unfold b
    rw [actual_london_soft_newton_divergence hDim hd y x]
    ring
  simp_rw [←hA]
  rw [integral_finset_sum _ (fun i _=>(H i).1)]
  simp_rw [fun i=>(H i).2.2,Finset.sum_neg_distrib]
  rw [←integral_finset_sum _ (fun i _=>(H i).2.1)]
  simp_rw [hB,neg_mul,integral_neg,neg_neg]

#print axioms actual_london_compact_scalar_integrable
#print axioms actual_london_soft_newton_coordinate_ibp
#print axioms actual_london_soft_newton_weak_divergence
end
end LondonLower
