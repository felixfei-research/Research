import ASEPGenericBrownianAllRealGaussianLaw
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepFiniteRangeMarkedRawDisplacementMean (D:Finset Site)(hD:∀z∈D,z≠0)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)
    (p:Site→ℝ)(hp:∀i,0≤p i)(k:Fin 2)(T:NNReal):
    (∫a,asepFiniteRangeMarkedAxisDisplacement D k T a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      (T:ℝ)*(1-ρ)*asepFiniteRangeRateMean D p k:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let b:ℝ:=(T:ℝ)*(1-ρ)*asepFiniteRangeRateMean D p k
  let F:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k T
  have hL:MemLp F 2 μ:=asepFiniteRangeMarkedCenteredDisplacementL2 D hD ρ hρ hρ1 p hp k T
  have hI:Integrable F μ:=hL.integrable (by norm_num)
  have he:(fun a=>asepFiniteRangeMarkedAxisDisplacement D k T a)=fun a=>F a+b:=by
    funext a;unfold F b asepFiniteRangeMarkedCenteredAxisDisplacement;ring
  have h0:∫a,F a ∂μ=0:=asepFiniteRangeMarkedCenteredDisplacementMeanZero D hD ρ hρ hρ1 p hp k T
  change (∫a,asepFiniteRangeMarkedAxisDisplacement D k T a ∂μ)=b
  rw [he,integral_add hI (integrable_const _),h0,integral_const]
  simp
theorem asepFiniteRangeMarkedRawDisplacementCovariance (D:Finset Site)(hD:∀z∈D,z≠0)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)
    (p:Site→ℝ)(hp:∀i,0≤p i)(k l:Fin 2)(T:NNReal):
    ProbabilityTheory.covariance (asepFiniteRangeMarkedAxisDisplacement D k T) (asepFiniteRangeMarkedAxisDisplacement D l T)
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      ∫a,asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k T a*asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p l T a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp:=by
  unfold ProbabilityTheory.covariance
  rw [asepFiniteRangeMarkedRawDisplacementMean D hD ρ hρ hρ1 p hp k T,asepFiniteRangeMarkedRawDisplacementMean D hD ρ hρ hρ1 p hp l T]
  rfl
theorem asepFiniteRangePhysicalPaperLiteralCovarianceFCLT (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hv:∃i,asepFiniteRangeRateMean S p i≠0)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}∪{z:Site|-z∈S∧0<p (-z)})=⊤):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg
    let X:=asepFiniteRangeMarkedAxisDisplacement D
    ∃A B C:ℝ,
      0<A∧0<C∧
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*ProbabilityTheory.covariance (X 0 T) (X 0 T) μ) atTop (𝓝 (A^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*ProbabilityTheory.covariance (X 1 T) (X 1 T) μ) atTop (𝓝 (B^2+C^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*ProbabilityTheory.covariance (X 0 T) (X 1 T) μ) atTop (𝓝 (A*B)))∧
      (∀H:NNReal,0<H→Tendsto (fun T:NNReal=>asepFiniteRangePhysicalHorizonCadlagLaw D ρ hρ hρ1 q.rate q.nonneg H (Real.sqrt (T:ℝ))) atTop
        (𝓝 (asepBrownianCadlagLaw (Real.sqrt (H:ℝ)*A) (Real.sqrt (H:ℝ)*B) (Real.sqrt (H:ℝ)*C)))):=by
  intro D q μ X
  obtain ⟨A,B,C,hA,hC,hMean,hCov,hWeak⟩:=asepFiniteRangePhysicalPaperFCLT ρ hρ hρ1 S hS p hp hpos hv hgen
  refine ⟨A,B,C,hA,hC,?_,hWeak⟩
  unfold X μ
  simp_rw [asepFiniteRangeMarkedRawDisplacementCovariance D (asepFiniteRangeCarrierNonzero S hS) ρ hρ hρ1 q.rate q.nonneg]
  simpa [pow_two] using hCov
#print axioms asepFiniteRangeMarkedRawDisplacementMean
#print axioms asepFiniteRangeMarkedRawDisplacementCovariance
#print axioms asepFiniteRangePhysicalPaperLiteralCovarianceFCLT
end
end ASEPTwoPin
