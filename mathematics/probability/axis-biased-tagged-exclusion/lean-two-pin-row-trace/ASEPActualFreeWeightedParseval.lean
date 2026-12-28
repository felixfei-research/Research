import ASEPActualFreeOrbitMultiplier
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem freeWeightedNormIntegral {n:ℕ} (u:FreeTupleSequence n) (f:C(UnitTorus2,ℂ)):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*‖freeTupleSpectrum u z‖^2))=
      ∑' k:FreeTupleIndex n→ℤ,ENNReal.ofReal (‖freeWeightedSeqCLM u f k‖^2):=by
  rw [←freeSpectrumNormIntegral (freeWeightedSeqCLM u f)]
  have h:freeTupleSpectrum (freeWeightedSeqCLM u f)=continuousMultiplier volume freeTotalMomentum (freeTotalMomentum_continuous n) f (freeTupleSpectrum u):=by
    unfold freeTupleSpectrum freeWeightedSeqCLM continuousMultiplierCLM
    change mFourierBasis.repr.symm (mFourierBasis.repr _)=_
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [h]
  apply lintegral_congr_ae
  filter_upwards [continuousMultiplier_ae volume freeTotalMomentum (freeTotalMomentum_continuous n) f (freeTupleSpectrum u)] with z hz
  rw [hz,norm_mul,mul_pow]

theorem orbitWeightedNormIntegral (u:JointOrbitSeq) (f:C(UnitTorus2,ℂ)):
    AEMeasurable (fun z:UnitTorus2=>ENNReal.ofReal (‖f z‖^2*‖jointMomentumSpectrum u z‖^2)) volume ∧
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (‖f z‖^2*‖jointMomentumSpectrum u z‖^2))=
       ∑' p:Fin 2→ℤ,ENNReal.ofReal (‖orbitWeightedSeqCLM u f p‖^2):=by
  have h:jointMomentumSpectrum (orbitWeightedSeqCLM u f)=continuousMultiplier volume id continuous_id f (jointMomentumSpectrum u):=by
    unfold jointMomentumSpectrum orbitWeightedSeqCLM continuousMultiplierCLM
    change mFourierBasis.repr.symm (mFourierBasis.repr _)=_
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  have ha:(fun z:UnitTorus2=>ENNReal.ofReal (‖jointMomentumSpectrum (orbitWeightedSeqCLM u f) z‖^2))=ᵐ[volume]
    fun z=>ENNReal.ofReal (‖f z‖^2*‖jointMomentumSpectrum u z‖^2):=by
    rw [h]
    filter_upwards [continuousMultiplier_ae volume id continuous_id f (jointMomentumSpectrum u)] with z hz
    rw [hz,id_eq,norm_mul,mul_pow]
  exact ⟨(actualSpectrumNorm_aemeasurable _).congr ha, (lintegral_congr_ae ha).symm.trans (actualSpectrumNorm_lintegral _)⟩

theorem freeWeightedAxisOrbitIntegral {n:ℕ} (a:FreeAxisDirection n) (u:FreeTupleSequence n)
    (f:C(UnitTorus2,ℂ)):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*‖freeTupleSpectrum u z‖^2))=
      ∫⁻ z:UnitTorus2,∑' r:FreeAxisRep a,ENNReal.ofReal (‖f z‖^2*‖jointMomentumSpectrum (freeAxisOrbitSeq a r u) z‖^2):=by
  letI:Countable (FreeAxisRep a):=Function.Injective.countable (f:=fun r:FreeAxisRep a=>r.val) Subtype.val_injective
  rw [freeWeightedNormIntegral,lintegral_tsum (fun r=>(orbitWeightedNormIntegral (freeAxisOrbitSeq a r u) f).1)]
  simp_rw [(orbitWeightedNormIntegral _ f).2,←freeAxisOrbitContinuousMultiply]
  exact (freeAxisOrbitNormSum a (freeWeightedSeqCLM u f)).symm

#print axioms freeWeightedAxisOrbitIntegral
end
end ASEPTwoPin
