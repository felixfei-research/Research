import ASEPActualDegreeOneGeneratorContinuous
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneWeightedOperatorSub (F:C(UnitTorus2,ℂ)) (u w:JointOrbitSeq):
    orbitWeightedSeqCLM (u-w) F=orbitWeightedSeqCLM u F-orbitWeightedSeqCLM w F:=by
  unfold orbitWeightedSeqCLM continuousMultiplierCLM
  change mFourierBasis.repr (continuousMultiplier volume id continuous_id F (jointMomentumSpectrum (u-w)))=
    mFourierBasis.repr (continuousMultiplier volume id continuous_id F (jointMomentumSpectrum u))-
      mFourierBasis.repr (continuousMultiplier volume id continuous_id F (jointMomentumSpectrum w))
  rw [←map_sub]
  apply congrArg mFourierBasis.repr
  have he:jointMomentumSpectrum (u-w)=jointMomentumSpectrum u-jointMomentumSpectrum w:=by unfold jointMomentumSpectrum;rw [map_sub]
  rw [he]
  apply Lp.ext
  filter_upwards [continuousMultiplier_ae volume id continuous_id F (jointMomentumSpectrum u-jointMomentumSpectrum w),
    continuousMultiplier_ae volume id continuous_id F (jointMomentumSpectrum u),
    continuousMultiplier_ae volume id continuous_id F (jointMomentumSpectrum w),
    Lp.coeFn_sub (jointMomentumSpectrum u) (jointMomentumSpectrum w),
    Lp.coeFn_sub (continuousMultiplier volume id continuous_id F (jointMomentumSpectrum u)) (continuousMultiplier volume id continuous_id F (jointMomentumSpectrum w))] with z h1 h2 h3 h4 h5
  rw [h1,h5,Pi.sub_apply,h2,h3,h4,Pi.sub_apply,mul_sub]

theorem actualDegreeOneWeightedOperatorNorm (F:C(UnitTorus2,ℂ)) (u:JointOrbitSeq):
    ‖orbitWeightedSeqCLM u F‖≤‖F‖*‖u‖:=by
  change ‖mFourierBasis.repr (continuousMultiplier volume id continuous_id F (jointMomentumSpectrum u))‖≤_
  rw [LinearIsometryEquiv.norm_map]
  have h:=continuousMultiplier_norm volume id continuous_id (jointMomentumSpectrum u) F
  change ‖continuousMultiplier volume id continuous_id F (jointMomentumSpectrum u)‖≤‖jointMomentumSpectrum u‖*‖F‖ at h
  unfold jointMomentumSpectrum at h
  rw [LinearIsometryEquiv.norm_map] at h
  exact h.trans_eq (mul_comm _ _)

theorem actualDegreeOneWeightedOperatorContinuous (F:C(UnitTorus2,ℂ)):
    Continuous (fun u:JointOrbitSeq=>orbitWeightedSeqCLM u F):=by
  have h:LipschitzWith ⟨‖F‖,norm_nonneg _⟩ (fun u:JointOrbitSeq=>orbitWeightedSeqCLM u F):=by
    apply LipschitzWith.of_dist_le_mul
    intro u w
    rw [dist_eq_norm,dist_eq_norm,←actualDegreeOneWeightedOperatorSub]
    exact actualDegreeOneWeightedOperatorNorm F (u-w)
  exact h.continuous

#print axioms actualDegreeOneWeightedOperatorContinuous
end
end ASEPTwoPin
