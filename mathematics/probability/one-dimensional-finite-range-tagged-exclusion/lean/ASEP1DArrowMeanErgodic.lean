import ASEP1DArrowShiftAverage
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem arrowShiftAverage_tendstoZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (x:LineJumpL2 ρ hρ hρ1 S):
    Tendsto (fun n=>arrowShiftAverage ρ hρ hρ1 S n (arrowProductEmbedding ρ hρ hρ1 S x)) atTop (𝓝 0):=by
  let A:=arrowProductEmbedding ρ hρ hρ1 S
  let B:=arrowShiftAverage ρ hρ hρ1 S
  rw [Metric.tendsto_atTop]
  intro ε hε
  have H:=lp.hasSum_single (by norm_num:(2:ENNReal)≠⊤) x
  have H':Tendsto (fun a:Finset (S×ℤ)=>∑i∈a,lp.single 2 i (x i)) atTop (𝓝 x):=H
  obtain ⟨a,ha⟩:=(Metric.tendsto_atTop.mp H') (ε/2) (by positivity)
  let y:=∑i∈a,lp.single 2 i (x i)
  have hy:‖x-y‖<ε/2:=by simpa [dist_eq_norm,norm_sub_rev x y,y] using ha a le_rfl
  have hY:Tendsto (fun n=>B n (A y)) atTop (𝓝 0):=by
    have E:=tendsto_finset_sum a (fun i hi=>arrowShiftAverage_singleTendsto ρ hρ hρ1 S i (x i))
    simpa only [Finset.sum_const_zero,y,map_sum,A,B] using E
  obtain ⟨N,hN⟩:=(Metric.tendsto_atTop.mp hY) (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  change dist (B n (A x)) 0<ε
  rw [dist_zero_right]
  calc
    ‖B n (A x)‖=‖B n (A (x-y))+B n (A y)‖:=by rw [←map_add,←map_add,sub_add_cancel]
    _≤‖B n (A (x-y))‖+‖B n (A y)‖:=norm_add_le _ _
    _≤‖x-y‖+‖B n (A y)‖:=by
      have E:=arrowShiftAverage_bound ρ hρ hρ1 S n (A (x-y))
      rw [LinearIsometry.norm_map] at E
      exact add_le_add_right E _
    _<ε:=by have E:=hN n hn;rw [dist_zero_right] at E;linarith
#print axioms arrowShiftAverage_tendstoZero
end
end ASEP1D
