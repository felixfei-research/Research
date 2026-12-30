import ASEP1DActualRankWeakEndpoints
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem orderRerootHilbert_ae (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (k:ℤ) (u:LineL2 ρ hρ hρ1):
    ∀ᵐη∂palmMeasure ρ hρ hρ1,orderRerootHilbert ρ hρ hρ1 k u η=u (orderReroot η k):=
  Lp.coeFn_compMeasurePreserving u (orderRerootMP ρ hρ hρ1 k)
theorem adjacentGradient_zeroMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u:LineL2 ρ hρ hρ1):
    ∫η,(orderRerootHilbert ρ hρ hρ1 1 u-u) η∂palmMeasure ρ hρ hρ1=0:=by
  let μ:=palmMeasure ρ hρ hρ1
  let P:=orderRerootHilbert ρ hρ hρ1 1
  have h1:(∫η,P u η∂μ)=∫η,u η∂μ:=by
    rw [integral_congr_ae (orderRerootHilbert_ae ρ hρ hρ1 1 u)]
    rw [←integral_map (orderRerootMP ρ hρ hρ1 1).measurable.aemeasurable (Lp.stronglyMeasurable u).measurable.aestronglyMeasurable,(orderRerootMP ρ hρ hρ1 1).map_eq]
  rw [integral_congr_ae (Lp.coeFn_sub (P u) u)]
  simp only [Pi.sub_apply]
  rw [integral_sub ((Lp.memLp (P u)).integrable (by norm_num)) ((Lp.memLp u).integrable (by norm_num)),h1,sub_self]
theorem weakAdjacentGradient_zeroMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (U:ℕ→LineL2 ρ hρ hρ1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (hU:∀f:(ℤ→Bool)→ℝ,Measurable f→∀C:ℝ,(∀η,|f η|≤C)→
        Tendsto (fun n=>∫η,f η*(orderRerootHilbert ρ hρ hρ1 1 (U n)-U n) η∂palmMeasure ρ hρ hρ1) atTop (𝓝 (∫η,f η*d η∂palmMeasure ρ hρ hρ1))):
    ∫η,d η∂palmMeasure ρ hρ hρ1=0:=by
  have E:=hU (fun _=>1) measurable_const 1 (fun _=>by norm_num)
  simp only [one_mul,adjacentGradient_zeroMean] at E
  exact (tendsto_nhds_unique tendsto_const_nhds E).symm
#print axioms orderRerootHilbert_ae
#print axioms adjacentGradient_zeroMean
#print axioms weakAdjacentGradient_zeroMean
end
end ASEP1D
