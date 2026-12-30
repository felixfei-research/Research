import ASEP1DOrientedGradientSum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem orientedGradientSum_weakPullback {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (g:α→(ℤ→Bool)) (hg:MeasurePreserving g μ (palmMeasure ρ hρ hρ1))
    (D:ℕ→LineL2 ρ hρ hρ1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (hD:∀f:(ℤ→Bool)→ℝ,Measurable f→∀C:ℝ,(∀η,|f η|≤C)→
      Tendsto (fun n=>∫η,f η*D n η∂palmMeasure ρ hρ hρ1) atTop (𝓝 (∫η,f η*d η∂palmMeasure ρ hρ hρ1)))
    (A:Set α) (j:ℤ):
    Tendsto (fun n=>∫a in A,orientedGradientSum (fun i=>D n (orderReroot (g a) i)) j∂μ) atTop
      (𝓝 (∫a in A,orientedGradientSum (fun i=>d (orderReroot (g a) i)) j∂μ)):=by
  let ν:=palmMeasure ρ hρ hρ1
  let P:=fun i=>orderRerootMP ρ hρ hρ1 i
  have hP(i:ℤ):MeasurePreserving (fun a=>orderReroot (g a) i) μ ν:=(P i).comp hg
  have E(i:ℤ):Tendsto (fun n=>∫a in A,D n (orderReroot (g a) i)∂μ) atTop (𝓝 (∫a in A,d (orderReroot (g a) i)∂μ)):=
    weakL1_pullback_eventLimit μ ν _ (hP i) A (fun n=>(D n: (ℤ→Bool)→ℝ)) d (fun n=>(Lp.stronglyMeasurable (D n)).measurable) (Lp.stronglyMeasurable d).measurable hD
  have hI(n:ℕ)(i:ℤ):Integrable (fun a=>D n (orderReroot (g a) i)) (μ.restrict A):=
    (((Lp.memLp (D n)).comp_measurePreserving (hP i)).integrable (by norm_num)).integrableOn
  have hJ(i:ℤ):Integrable (fun a=>d (orderReroot (g a) i)) (μ.restrict A):=
    (((Lp.memLp d).comp_measurePreserving (hP i)).integrable (by norm_num)).integrableOn
  unfold orientedGradientSum
  by_cases hj:0≤j
  · simp only [if_pos hj]
    have hEq(n:ℕ):(∫a in A,∑i∈Finset.range j.toNat,D n (orderReroot (g a) i)∂μ)=∑i∈Finset.range j.toNat,∫a in A,D n (orderReroot (g a) i)∂μ:=integral_finset_sum _ (fun i hi=>hI n i)
    have hEq0:(∫a in A,∑i∈Finset.range j.toNat,d (orderReroot (g a) i)∂μ)=∑i∈Finset.range j.toNat,∫a in A,d (orderReroot (g a) i)∂μ:=integral_finset_sum _ (fun i hi=>hJ i)
    simp_rw [hEq,hEq0]
    exact tendsto_finset_sum _ (fun i hi=>E i)
  · simp only [if_neg hj,integral_neg]
    have hEq(n:ℕ):(∫a in A,∑i∈Finset.range (-j).toNat,D n (orderReroot (g a) (-(i:ℤ)-1))∂μ)=∑i∈Finset.range (-j).toNat,∫a in A,D n (orderReroot (g a) (-(i:ℤ)-1))∂μ:=integral_finset_sum _ (fun i hi=>hI n _)
    have hEq0:(∫a in A,∑i∈Finset.range (-j).toNat,d (orderReroot (g a) (-(i:ℤ)-1))∂μ)=∑i∈Finset.range (-j).toNat,∫a in A,d (orderReroot (g a) (-(i:ℤ)-1))∂μ:=integral_finset_sum _ (fun i hi=>hJ _)
    simp_rw [hEq,hEq0]
    exact (tendsto_finset_sum (Finset.range (-j).toNat) (fun i hi=>E (-(i:ℤ)-1))).neg
#print axioms orientedGradientSum_weakPullback
end
end ASEP1D
