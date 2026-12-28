import ASEPActualDriftLogWeight
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1500000

theorem actualFreeDriftLogMassExact (n:ℕ) (hn:0<n) (ρ:ℝ) (v:Fin 2→ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal ((parentDriftMultiplier ρ v z)^2*
      (parentRadiusLog z)^2*‖freeTupleSpectrum (actualFreeTupleSeq n g hg) z‖^2))=
      ∫⁻ z:UnitTorus2,ENNReal.ofReal ((actualReferenceFiberDrift ρ v z)^2*
        (Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2)*
          actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z):=by
  let u:=actualFreeTupleSeq n g hg
  let f:=fun j:ℕ=>fun z:FreeTupleTorus n=>ENNReal.ofReal (‖driftLogTrunc n j ρ v (freeTotalMomentum z)‖^2)*ENNReal.ofReal (‖freeTupleSpectrum u z‖^2)
  let h:=fun j:ℕ=>fun z:UnitTorus2=>ENNReal.ofReal (‖driftLogTrunc n j ρ v z‖^2)*actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)
  have hf:∀j,AEMeasurable (f j) volume:=by
    intro j
    exact (((driftLogTrunc n j ρ v).continuous.comp (freeTotalMomentum_continuous n)).aemeasurable.norm.pow aemeasurable_const).ennreal_ofReal.mul
      ((Lp.memLp (freeTupleSpectrum u)).aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const).ennreal_ofReal
  have hh:∀j,AEMeasurable (h j) volume:=by
    intro j
    exact ((driftLogTrunc n j ρ v).continuous.aemeasurable.norm.pow aemeasurable_const).ennreal_ofReal.mul (actualReferenceFiberMass_measurable n hn g hg)
  have hfmono:∀ᵐ z:FreeTupleTorus n ∂volume,Monotone fun j=>f j z:=ae_of_all _ fun z j k hjk=>
    mul_le_mul_right' (driftLogTrunc_mono n ρ v (freeTotalMomentum z) hjk) _
  have hhmono:∀ᵐ z:UnitTorus2 ∂volume,Monotone fun j=>h j z:=ae_of_all _ fun z j k hjk=>
    mul_le_mul_right' (driftLogTrunc_mono n ρ v z hjk) _
  have hEq:∀j,(∫⁻ z,f j z)=∫⁻ z,h j z:=by
    intro j
    simpa only [f,h,←ENNReal.ofReal_mul (sq_nonneg _),u] using actualFreeWeightedMassExact n hn g hg (driftLogTrunc n j ρ v)
  calc
    _=(∫⁻ z,⨆j,f j z):=by
      apply lintegral_congr
      intro z
      dsimp only [f]
      rw [←ENNReal.iSup_mul,driftLogTrunc_iSup,←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      rfl
    _=⨆j,∫⁻ z,f j z:=lintegral_iSup' hf hfmono
    _=⨆j,∫⁻ z,h j z:=by simp_rw [hEq]
    _=(∫⁻ z,⨆j,h j z):=(lintegral_iSup' hh hhmono).symm
    _=_:=by
      apply lintegral_congr
      intro z
      dsimp only [h]
      rw [←ENNReal.iSup_mul,driftLogTrunc_iSup]

#print axioms actualFreeDriftLogMassExact
end
end ASEPTwoPin
