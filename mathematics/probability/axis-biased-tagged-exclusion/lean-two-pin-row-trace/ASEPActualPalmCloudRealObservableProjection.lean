import ASEPActualPalmResidualProjectedMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCloudBernoulliRealLpContinuous (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    Continuous (actualPalmCloudBernoulliRealLp ρ hρ hρ1):=by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using actualPalmCloudBernoulliRealLpDistance ρ hρ hρ1 a b

theorem actualPalmCloudBernoulliRealLpProjection (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2):
    actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmRealLp f)=actualPalmCloudBernoulliRealLp ρ hρ hρ1 f:=by
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  let R:=actualPalmCloudBernoulliRealLp ρ hρ hρ1
  have hR:=actualPalmCloudBernoulliRealLpContinuous ρ hρ hρ1
  refine (actualPalmSupL2MapDenseRange ρ hρ hρ1).induction_on
    (p:=fun f=>R (actualPalmRealLp f)=R f) f (isClosed_eq (hR.comp actualPalmRealLpLipschitz.continuous) hR) ?_
  intro F
  refine actualPalmCylinderSupInclusionDense.induction_on
    (p:=fun F=>R (actualPalmRealLp (J F))=R (J F)) F
      (isClosed_eq ((hR.comp actualPalmRealLpLipschitz.continuous).comp J.continuous) (hR.comp J.continuous)) ?_
  intro G
  obtain ⟨V,g,hG,he⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 G
  let s:=Real.sqrt (ρ*(1-ρ))
  have hF:actualPalmCylinderSupInclusion G=actualPalmSupCylinderClosedVector ρ s V g:=by apply Subtype.ext;apply lp.ext;exact he
  rw [hF]
  unfold J R
  rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hG,actualPalmRealLpCylinder,
    ←actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V (actualPalmRealCoeffMap∘g) (actualPalmCylinderRealCoeffSupport V g hG),
    ←actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hG,
    actualPalmCloudBernoulliRealLpSup,actualPalmCloudBernoulliRealLpSup]
  unfold actualPalmBernoulliSupRealLp
  apply MemLp.toLp_congr
  apply Eventually.of_forall
  intro η
  change (actualCylinderEval ρ s V (actualPalmRealCoeffMap∘g) η).re=(actualCylinderEval ρ s V g η).re
  rw [actualPalmCylinderRealCoeffEval]
  rfl

theorem actualPalmCloudEnvAdditiveRealProjection (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2) (t:NNReal) (a:ActualPalmMarkedRealTimePath):
    actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmRealLp f) t a=actualPalmCloudEnvAdditive ρ hρ hρ1 f t a:=by
  unfold actualPalmCloudEnvAdditive actualPalmCloudEnvObs
  simp_rw [actualPalmCloudBernoulliRealLpProjection]

#print axioms actualPalmCloudBernoulliRealLpContinuous
#print axioms actualPalmCloudBernoulliRealLpProjection
#print axioms actualPalmCloudEnvAdditiveRealProjection
end
end ASEPTwoPin
