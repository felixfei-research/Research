import ASEPActualFreeMassOrbitSum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualFreeWeightedMassExact (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (w:C(UnitTorus2,ℂ)):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖w (freeTotalMomentum z)‖^2*‖freeTupleSpectrum (actualFreeTupleSeq n g hg) z‖^2))=
      ∫⁻ z:UnitTorus2,ENNReal.ofReal (‖w z‖^2)*actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z):=by
  let a:FreeAxisDirection n:=((⟨0,hn⟩,0),false)
  let u:=actualFreeTupleSeq n g hg
  change (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖w (freeTotalMomentum z)‖^2*‖freeTupleSpectrum u z‖^2))=_
  rw [freeWeightedAxisOrbitIntegral a u w]
  letI:Countable (FreeAxisRep a):=Function.Injective.countable (f:=fun r:FreeAxisRep a=>r.val) Subtype.val_injective
  have he:∀ᵐ z:UnitTorus2 ∂volume,∀r:FreeAxisRep a,
      jointMomentumSpectrum (freeAxisOrbitSeq a r u) z=
      tupleZeroExtension (actualReferenceFiberOfSpectrum n hn g hg z) (freeTupleIndexEquiv n r.val):=by
    rw [ae_all_iff]
    intro r
    unfold u
    rw [actualFreeOrbitLine n hn]
    exact actualTupleLineSpectrum n hn g hg (freeTupleIndexEquiv n r.val)
  apply lintegral_congr_ae
  filter_upwards [he] with z hz
  simp_rw [hz,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.tsum_mul_left]
  let χ:=fun p:Fin 2→ℤ=>mFourier (-p) z
  rw [actualFreeAxisTupleFiberMass n hn χ (actualReferenceFiberOfSpectrum n hn g hg z)
    (actualReferenceSpectrum_covariant n hn g hg z) (fun p=>mFourier_point_norm (-p) z) a]

#print axioms actualFreeWeightedMassExact
end
end ASEPTwoPin
