import ASEP1DHorizontalBrownianLaw
import ASEPFiniteRangePhysicalInfiniteContinuousTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 7000000
theorem canonicalLinePhysicalKernel (S:Finset ℤ) (p:ℤ→ℝ) (z:ℤ):
    lineKernelZeroExtend S p z=(if z∈S then p z else 0):=rfl
theorem canonicalLineVelocity (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ):
    taggedVelocity (lineSignedCarrier S) ρ (lineKernelZeroExtend S p)=(1-ρ)*(∑z∈S,p z*(z:ℝ)):=by
  unfold taggedVelocity meanJump
  congr 1
  simp_rw [mul_comm (↑_ :ℝ) (lineKernelZeroExtend S p _)]
  exact lineKernelZeroExtend_drift S p
theorem canonicalLineDiffusivePathEval (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ)
    (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport (lineSignedCarrier S))) (T t:NNReal):
    let D:=lineSignedCarrier S
    let q:=lineKernelZeroExtend S p
    let x:=asepFiniteRangePhysicalInfinitePath (embeddedSupport D) ρ (embeddedRate q) (Real.sqrt (T:ℝ)) ω
    asepJ1InfiniteEval x 0 t=(Real.sqrt (T:ℝ))⁻¹*((tagPosition D ω (T*t):ℝ)-((T*t:NNReal):ℝ)*(1-ρ)*(∑z∈S,p z*(z:ℝ)))∧
    asepJ1InfiniteEval x 1 t=0:=by
  intro D q x
  have H:=actualLineInfinitePath_evaluation D ρ q (Real.sqrt (T:ℝ)) ω t
  have htime:((Real.sqrt (T:ℝ))^2).toNNReal=T:=by simp [Real.sq_sqrt (NNReal.coe_nonneg _)]
  rw [htime] at H
  have hv:=canonicalLineVelocity S ρ p
  change taggedVelocity D ρ q=_ at hv
  rw [hv] at H
  refine ⟨?_,H.2⟩
  change asepJ1InfiniteEval x 0 t=_
  rw [show x=asepFiniteRangePhysicalInfinitePath (embeddedSupport D) ρ (embeddedRate q) (Real.sqrt (T:ℝ)) ω from rfl,H.1]
  ring
theorem ordinaryTaggedPaperMainTheorem (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z∈S,0≤p z) (hS:0∉S)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    let D:=lineSignedCarrier S
    let q:=lineKernelZeroExtend S p
    let hq:=lineKernelZeroExtend_nonneg S p hp
    let μ:=pathLaw D ρ hρ hρ1 q hq
    let m:=∑z∈S,p z*(z:ℝ)
    ∃c:ℝ,(1-ρ)*|m|≤c∧0<c∧
      (∀t:NNReal,(∫ω,(tagPosition D ω t:ℝ)∂μ)=(t:ℝ)*(1-ρ)*m)∧
      (∀s t:NNReal,Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*ProbabilityTheory.covariance (fun ω=>(tagPosition D ω (T*s):ℝ)) (fun ω=>(tagPosition D ω (T*t):ℝ)) μ) atTop (𝓝 (((min s t:NNReal):ℝ)*c)))∧
      Tendsto (fun T:NNReal=>asepFiniteRangePhysicalInfiniteLaw (embeddedSupport D) ρ hρ hρ1 (embeddedRate q) (embeddedRate_nonneg q hq) (Real.sqrt (T:ℝ))) atTop (𝓝 (asepBrownianInfiniteCadlagLaw (Real.sqrt c) 0 0))∧
      (∀H:NNReal,Tendsto (fun T:NNReal=>(asepFiniteRangePhysicalInfiniteLaw (embeddedSupport D) ρ hρ hρ1 (embeddedRate q) (embeddedRate_nonneg q hq) (Real.sqrt (T:ℝ))).map (asepJ1InfiniteHorizonRestrictMeasurable H).aemeasurable) atTop
      (𝓝 ((asepBrownianInfiniteCadlagLaw (Real.sqrt c) 0 0).map (asepJ1InfiniteHorizonRestrictMeasurable H).aemeasurable)))∧
      (∀ω (T t:NNReal),let x:=asepFiniteRangePhysicalInfinitePath (embeddedSupport D) ρ (embeddedRate q) (Real.sqrt (T:ℝ)) ω
        asepJ1InfiniteEval x 0 t=(Real.sqrt (T:ℝ))⁻¹*((tagPosition D ω (T*t):ℝ)-((T*t:NNReal):ℝ)*(1-ρ)*m)∧asepJ1InfiniteEval x 1 t=0)∧
      (∀t:NNReal,∀ᵐx∂(asepBrownianInfiniteCadlagLaw (Real.sqrt c) 0 0:Measure ASEPJ1InfiniteCadlagPath),asepJ1InfiniteEval x 1 t=0):=by
  intro D q hq μ m
  obtain ⟨c,hc1,hc,hCov,hWeak⟩:=ordinaryTaggedExclusionFiniteRangeFCLT ρ hρ hρ1 S p hp hS hpos hgen hm
  refine ⟨c,hc1,hc,?_,hCov,hWeak,?_,canonicalLineDiffusivePathEval S ρ p,horizontalBrownianInfinite_axisOneZero _⟩
  · intro t
    change (∫ω,(tagPosition D ω t:ℝ)∂μ)=(t:ℝ)*(1-ρ)*m
    rw [actualTagPositionMean D (lineSignedCarrier_nonzero S hS) ρ hρ hρ1 q hq]
    have hv:=canonicalLineVelocity S ρ p
    change taggedVelocity D ρ q=(1-ρ)*m at hv
    rw [hv]
    ring
  · intro H
    exact asepGenericProbabilityWeakAEContinuousMap atTop _ _ hWeak _ (asepJ1InfiniteHorizonRestrictMeasurable H)
      (asepBrownianInfiniteContinuousMapAE (Real.sqrt c) 0 0 _ (asepJ1InfiniteHorizonRestrictContinuousAt H))
#print axioms canonicalLinePhysicalKernel
#print axioms canonicalLineVelocity
#print axioms canonicalLineDiffusivePathEval
#print axioms ordinaryTaggedPaperMainTheorem
end
end ASEP1D
