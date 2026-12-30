import ASEP1DMarkedWeakEndpointNegligible
import ASEP1DActualRankDiffusiveMomentGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem markedWeakEndpoint_negligible_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (U:ℕ→LineL2 ρ hρ hρ1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (χ₁ χ₀:NNReal→LinePathL2 S ρ hρ hρ1 p hp)
    (hD:∀f:(ℤ→Bool)→ℝ,Measurable f→∀C:ℝ,(∀η,|f η|≤C)→
        Tendsto (fun n=>∫η,f η*(orderRerootHilbert ρ hρ hρ1 1 (U n)-U n) η∂palmMeasure ρ hρ hρ1) atTop (𝓝 (∫η,f η*d η∂palmMeasure ρ hρ hρ1)))
    (hχ₁:∀T w,Tendsto (fun n=>inner ℝ w (lineObservedPullback true S hS0 ρ hρ hρ1 p hp hpos T (U n)-lineObservedPullback true S hS0 ρ hρ hρ1 p hp hpos 0 (U n))) atTop (𝓝 (inner ℝ w (χ₁ T))))
    (hχ₀:∀T w,Tendsto (fun n=>inner ℝ w (lineObservedPullback false S hS0 ρ hρ hρ1 p hp hpos T (U n)-lineObservedPullback false S hS0 ρ hρ hρ1 p hp hpos 0 (U n))) atTop (𝓝 (inner ℝ w (χ₀ T))))
    (hSub:Tendsto (fun T:NNReal=>(∫a,|χ₀ T a|∂pathLaw S ρ hρ hρ1 p hp)/Real.sqrt (T:ℝ)) atTop (𝓝 0)):
    Tendsto (fun T:NNReal=>∫a,min 1 (|χ₁ T a|/Real.sqrt (T:ℝ))∂pathLaw S ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let a:=fun T=>∫ω,|χ₀ T ω|∂μ
  let b:=fun N=>∫η,palmBothMax ρ hρ hρ1 d N η∂palmMeasure ρ hρ hρ1
  let C:=(Real.sqrt (rankSquareCoefficientBound S p)+3*Real.sqrt (2*rankDualEnergyConstant_general S p δ L/δ)+Real.sqrt (4*rankDualEnergyConstant_general S p δ L/δ))^2
  let f:=fun T:NNReal=>∫ω,min 1 (|χ₁ T ω|/Real.sqrt (T:ℝ))∂μ
  have hd:=weakAdjacentGradient_zeroMean ρ hρ hρ1 U d hD
  have hb:Tendsto (fun n=>b n/(n:ℝ)) atTop (𝓝 0):=palmBothMax_scaledLimit ρ hρ hρ1 d hd
  have hf:∀T,0≤f T:=fun T=>integral_nonneg (fun _=>le_min (by norm_num) (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
  apply rankTruncatedDiffusive_limit a f b C (sq_nonneg _) hSub hb hf
  intro T hT N hN
  have H:=actualWeakRankEndpointIdentity ρ hρ hρ1 S hS0 p hp hpos T U d (χ₁ T) (χ₀ T) hD (hχ₁ T) (hχ₀ T)
  have E:=rankEndpointTruncated_expected ρ hρ hρ1 S hS0 p hp hpos T hT d (χ₁ T) (χ₀ T) H N hN
  have HR:=actualOrderRank_diffusiveMoment_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ hpos T hT
  exact E.trans (add_le_add_left (div_le_div_of_nonneg_right HR (sq_nonneg (N:ℝ))) _)
#print axioms markedWeakEndpoint_negligible_general
end
end ASEP1D
