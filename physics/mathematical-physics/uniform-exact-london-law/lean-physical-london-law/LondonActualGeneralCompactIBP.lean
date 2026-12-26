import LondonActualUniformUpperExplicit
import LondonActualSoftNewtonWeakDivergence

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

theorem actual_london_compact_arbitrary_coordinate_ibp
    (e:E)(g:E→ℝ)(G:E→E)(hg:Continuous g)(hG:Continuous G)
    (hGD:∀x,HasFDerivAt g (innerSL ℝ (G x)) x)(U:E→ℝ)(V:E→E)
    (hU:Continuous U)(hV:Continuous V)(hD:∀x,HasFDerivAt U (innerSL ℝ (V x)) x)
    {R:ℝ}(hR:0<R)(hs:∀x,R≤‖x‖→U x=0):
    let A:=fun x=>g x*inner ℝ e (V x)
    let B:=fun x=>U x*inner ℝ e (G x)
    Integrable A μ ∧ Integrable B μ ∧ (∫x,A x ∂μ)=-(∫x,B x ∂μ):=by
  let A:=fun x=>g x*inner ℝ e (V x)
  let B:=fun x=>U x*inner ℝ e (G x)
  let P:=fun x=>g x*U x
  let J:=fun x=>g x • V x+U x • G x
  have hP:Continuous P:=hg.mul hU
  have hJ:Continuous J:=(hg.smul hV).add (hU.smul hG)
  have hPD(x:E):HasFDerivAt P (innerSL ℝ (J x)) x:=by
    have H:=(hGD x).mul (hD x)
    convert H using 1
    ext v
    unfold J
    simp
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

#print axioms actual_london_compact_arbitrary_coordinate_ibp
end
end LondonLower
