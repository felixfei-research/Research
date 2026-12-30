import ASEP1DPhysicalCadlagFCLT
import ASEPFiniteRangePhysicalInfiniteEvaluation
import ASEPFiniteRangePhysicalInfiniteFCLT
import ASEP1DFiniteKernelSignedCarrier
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualPhysicalInfiniteFCLT (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    let D:=embeddedSupport S
    let q:=embeddedRate p
    let μ:=pathLaw S ρ hρ hρ1 p hp
    ∃c:ℝ,(1-ρ)*|meanJump S p|≤c∧0<c∧
      (∀s t:NNReal,Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*ProbabilityTheory.covariance (fun ω=>(tagPosition S ω (T*s):ℝ)) (fun ω=>(tagPosition S ω (T*t):ℝ)) μ) atTop (𝓝 (((min s t:NNReal):ℝ)*c)))∧
      Tendsto (fun T:NNReal=>asepFiniteRangePhysicalInfiniteLaw D ρ hρ hρ1 q (embeddedRate_nonneg p hp) (Real.sqrt (T:ℝ))) atTop (𝓝 (asepBrownianInfiniteCadlagLaw (Real.sqrt c) 0 0)):=by
  intro D q μ
  obtain ⟨c,hc1,hc,hCov,H⟩:=actualPhysicalCadlagFCLTCovariance ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  refine ⟨c,hc1,hc,?_,?_⟩
  · intro s t
    apply (hCov s t).congr
    intro T
    congr 1
    unfold ProbabilityTheory.covariance
    rw [actualTagPositionMean S hS ρ hρ hρ1 p hp,actualTagPositionMean S hS ρ hρ hρ1 p hp]
    simp_rw [embeddedCenteredAxis_zero]
    rfl
  · have hHorizon(H0:NNReal)(hH:0<H0):
        Tendsto (asepFiniteRangePhysicalHorizonCadlagLaw D ρ hρ hρ1 q (embeddedRate_nonneg p hp) H0) atTop (𝓝 (asepBrownianHorizonCadlagLaw (Real.sqrt c) 0 0 H0)):=by
      have hcH:0<Real.sqrt (H0:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hH)
      have hT:Tendsto (fun r:ℝ=>r*Real.sqrt (H0:ℝ)) atTop atTop:=by
        simp_rw [mul_comm _ (Real.sqrt (H0:ℝ))]
        exact (tendsto_const_mul_atTop_of_pos hcH).2 tendsto_id
      exact (ProbabilityMeasure.continuous_map (asepJ1CadlagScaleLipschitz (Real.sqrt (H0:ℝ))).continuous).continuousAt.tendsto.comp (H.comp hT)
    have hglob:=asepFiniteRangePhysicalGlobalWeakFromHorizon D ρ hρ hρ1 q (embeddedRate_nonneg p hp) (Real.sqrt c) 0 0 (by
      intro N
      rw [asepBrownianInfiniteHorizonLawEquality,←asepBrownianHorizonCadlagLawScaling]
      exact hHorizon _ (asepJ1IntegerHorizonPos N))
    exact (asepFiniteRangePhysicalInfiniteWeakFromGlobal D ρ hρ hρ1 q (embeddedRate_nonneg p hp) (Real.sqrt c) 0 0 hglob).comp asepBrownianDiffusiveSqrtAtTop
theorem actualLineInfinitePath_evaluation (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (r:ℝ)
    (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):
    asepJ1InfiniteEval (asepFiniteRangePhysicalInfinitePath (embeddedSupport S) ρ (embeddedRate p) r ω) 0 t=
      r⁻¹*((tagPosition S ω ((r^2).toNNReal*t):ℝ)-(((r^2).toNNReal*t:NNReal):ℝ)*taggedVelocity S ρ p)∧
    asepJ1InfiniteEval (asepFiniteRangePhysicalInfinitePath (embeddedSupport S) ρ (embeddedRate p) r ω) 1 t=0:=by
  constructor
  · rw [asepFiniteRangePhysicalInfiniteEval,embeddedCenteredAxis_zero]
  · rw [asepFiniteRangePhysicalInfiniteEval,embeddedCenteredAxis_one,mul_zero]
theorem lineSignedCarrier_rangeBound (S:Finset ℤ):∃L:ℤ,1≤L∧∀z∈lineSignedCarrier S,|z|≤L:=by
  let D:=lineSignedCarrier S
  refine ⟨1+∑z∈D,|z|,by have H:0≤∑z∈D,|z|:=Finset.sum_nonneg fun _ _=>abs_nonneg _;linarith,?_⟩
  intro z hz
  linarith [Finset.single_le_sum (f:=fun x:ℤ=>|x|) (fun _ _=>abs_nonneg _) hz]
theorem ordinaryTaggedExclusionFiniteRangeFCLT (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z∈S,0≤p z) (hS:0∉S)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    let D:=lineSignedCarrier S
    let q:=lineKernelZeroExtend S p
    let hq:=lineKernelZeroExtend_nonneg S p hp
    let μ:=pathLaw D ρ hρ hρ1 q hq
    ∃c:ℝ,(1-ρ)*|∑z∈S,p z*(z:ℝ)|≤c∧0<c∧
      (∀s t:NNReal,Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*ProbabilityTheory.covariance (fun ω=>(tagPosition D ω (T*s):ℝ)) (fun ω=>(tagPosition D ω (T*t):ℝ)) μ) atTop (𝓝 (((min s t:NNReal):ℝ)*c)))∧
      Tendsto (fun T:NNReal=>asepFiniteRangePhysicalInfiniteLaw (embeddedSupport D) ρ hρ hρ1 (embeddedRate q) (embeddedRate_nonneg q hq) (Real.sqrt (T:ℝ))) atTop (𝓝 (asepBrownianInfiniteCadlagLaw (Real.sqrt c) 0 0)):=by
  intro D q hq μ
  obtain ⟨L,hL,hZ⟩:=lineSignedCarrier_rangeBound S
  have hD:=lineSignedCarrier_nonzero S hS
  have hsym:=lineSignedCarrier_sym S
  have hQpos:0<∑z∈D,q z:=by rw [lineKernelZeroExtend_total];exact hpos
  have hQgen:AddSubgroup.closure (labPositiveSteps D q)=⊤:=by rw [lineKernelZeroExtend_positive];exact hgen
  have hQm:(∑z∈D,q z*(z:ℝ))≠0:=by rw [lineKernelZeroExtend_drift];exact hm
  obtain ⟨c,hc1,hc,hCov,H⟩:=actualPhysicalInfiniteFCLT ρ hρ hρ1 D q hq hD hsym L hL hZ hQpos hQgen hQm
  refine ⟨c,?_,hc,hCov,H⟩
  unfold meanJump at hc1
  simp_rw [mul_comm (↑_ :ℝ) (q _)] at hc1
  rw [lineKernelZeroExtend_drift] at hc1
  exact hc1
#print axioms actualPhysicalInfiniteFCLT
#print axioms actualLineInfinitePath_evaluation
#print axioms lineSignedCarrier_rangeBound
#print axioms ordinaryTaggedExclusionFiniteRangeFCLT
end
end ASEP1D
