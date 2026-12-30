import ASEP1DGapBoundedCylinderLp
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem gapBoundedCylinderLp_dense (μ:Measure (ℤ→ℕ)) [IsFiniteMeasure μ] (u:Lp ℝ 1 μ):
    u∈(gapBoundedCylinderLp μ).topologicalClosure:=by
  let Q:=gapBoundedCylinderLp μ
  apply Lp.induction (p:=1) (μ:=μ) (hp_ne_top:=by norm_num) (motive:=fun u=>u∈Q.topologicalClosure)
  · intro c A hA hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨B,hB,hF,hE⟩:=finiteCoordApprox_all μ A hA (ε/(|c| +1)) (by positivity)
    refine ⟨indicatorConstLp (μ:=μ) 1 hB (measure_ne_top _ _) c,gapFiniteEvent_indicatorMem μ B hB hF c,?_⟩
    rw [dist_comm,gapIndicator_distance,symmDiff_comm B A]
    have H:μ.real (symmDiff A B)*(|c| +1)<ε:=(lt_div_iff₀ (by positivity)).mp hE
    nlinarith only [H,show 0≤μ.real (symmDiff A B) from ENNReal.toReal_nonneg]
  · intro f g hf hg hdis h1 h2
    exact Q.topologicalClosure.add_mem h1 h2
  · exact Q.isClosed_topologicalClosure
theorem gapL1_finiteCylinderApprox (μ:Measure (ℤ→ℕ)) [IsFiniteMeasure μ] (u:Lp ℝ 1 μ) (ε:ℝ) (hε:0<ε):
    ∃F:(ℤ→ℕ)→ℝ,∃V:Finset ℤ,∃C:ℝ,Measurable F∧gapCylinderSupport V F∧(∀g,|F g|≤C)∧
      (∫g,|u g-F g|∂μ)<ε:=by
  obtain ⟨v,hv,hd⟩:=Metric.mem_closure_iff.mp (gapBoundedCylinderLp_dense μ u) ε hε
  obtain ⟨F,V,C,hF,hV,hC,hEq⟩:=hv
  refine ⟨F,V,C,hF,hV,hC,?_⟩
  rw [LpOne_dist_integral] at hd
  have E:(∫g,|u g-F g|∂μ)=∫g,|u g-v g|∂μ:=by
    apply integral_congr_ae
    filter_upwards [hEq] with g hg
    rw [hg]
  rwa [E]
#print axioms gapBoundedCylinderLp_dense
#print axioms gapL1_finiteCylinderApprox
end
end ASEP1D
