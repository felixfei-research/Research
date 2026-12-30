import ASEP1DRankCorrectedLineCylinder
import ASEP1DLineCylinderHistoryIntegralError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 800000
def actualRankCorrectedStep (S:Finset ℤ) (F:LineCylinderSpace) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s d:NNReal):ℝ:=
  rankCorrectedStep S (F.1 ∘ lineConfig) (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)
      (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d))
theorem actualRankCorrectedStep_square_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:LineCylinderSpace) (s d:NNReal):
    Integrable (fun a=>(actualRankCorrectedStep S F a s d)^2) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨C,hC⟩:=F.2.2.1
  have hMF:Measurable (F.1:(ℤ→Bool)→ℝ):=F.2.1
  have hM:Measurable ((F.1 ∘ lineConfig):(Site→Bool)→ℝ):=hMF.comp lineConfig_measurable
  have H0:Measurable (fun z:ASEPFiniteRangeMarkedState (embeddedSupport S)×ASEPFiniteRangeMarkedState (embeddedSupport S)=>rankCorrectedStep S (F.1 ∘ lineConfig) z.1 z.2):=rankCorrectedStep_jointMeasurable S _ hM
  have H:Measurable (fun a=>actualRankCorrectedStep S F a s d):=by
    change Measurable ((fun z:ASEPFiniteRangeMarkedState (embeddedSupport S)×ASEPFiniteRangeMarkedState (embeddedSupport S)=>rankCorrectedStep S (F.1 ∘ lineConfig) z.1 z.2) ∘ (fun a=>(asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s,asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d))))
    exact H0.comp ((asepFiniteRangeMarkedJointRegularizationMeasurable _ _).prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable _ _))
  apply Integrable.of_bound (H.pow_const 2).stronglyMeasurable.aestronglyMeasurable ((rankStepBound S+2*C)^2)
  apply Eventually.of_forall;intro a
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H:=rankCorrectedStep_bound S (F.1 ∘ lineConfig) C (fun η=>hC (lineConfig η)) (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s) (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d))
  exact sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H)
theorem actualRankCorrectedStep_history_coefficient (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1) (C:ℝ) (hC:∀η,|F.1 η|≤C)
    (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s):
    |(∫a in B,(actualRankCorrectedStep S F a s d)^2 ∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,(d:ℝ)*rankCorrectedLineCoefficient S p R L F.1 (lineObserved true S a s)∂pathLaw S ρ hρ hρ1 p hp)|≤
      rankCorrectedTaylorConstant S p (lineCylinderWindow R) C*(d:ℝ)^2:=by
  have hMF:Measurable (F.1:(ℤ→Bool)→ℝ):=F.2.1
  have hM:Measurable ((F.1 ∘ lineConfig):(Site→Bool)→ℝ):=hMF.comp lineConfig_measurable
  have H:=rankCorrectedStep_square_history_firstOrder S ρ hρ hρ1 p hp hpos (F.1 ∘ lineConfig) (lineCylinderWindow R)
    (lineConfigCylinder_support R F.1 hF) hM C (fun η=>hC (lineConfig η)) (rankCorrectedCoefficient_measurable S p _ _ hM) s d hd hsmall B hB
  have he:(fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>(d:ℝ)*rankCorrectedCoefficient S p (F.1 ∘ lineConfig) (lineCylinderWindow R) (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s))=(fun a=>(d:ℝ)*rankCorrectedLineCoefficient S p R L F.1 (lineObserved true S a s)):=by
    funext a
    congr 1
    exact rankCorrectedCoefficient_line S hS p R L hR hL hZ F.1 hF _
  rw [he] at H
  exact H
#print axioms actualRankCorrectedStep_square_integrable
#print axioms actualRankCorrectedStep_history_coefficient
end
end ASEP1D
