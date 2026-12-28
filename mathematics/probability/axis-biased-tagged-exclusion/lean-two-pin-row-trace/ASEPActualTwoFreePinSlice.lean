import ASEPActualTwoFreePinPartialFourier
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : IsProbabilityMeasure twoPinHaar:=by unfold twoPinHaar;infer_instance

theorem actualTwoFreePinSlice_coeff (m:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (a b:Site) (p:FreeTupleIndex m→ℤ):
    actualFreeTupleSeq m (pinSlice a (pinSlice b g)) (pinSlice_l2 (pinSlice b g) a (pinSlice_l2 g b hg)) p=
      (↑(Real.sqrt (((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ))):ℂ)*actualFreeTupleSeq (m+2) g hg
        (freeTwoPinJoin p (jointIndexEquiv.symm a) (jointIndexEquiv.symm b)):=by
  rw [actualFreePinSlice_coeff m (pinSlice b g) (pinSlice_l2 g b hg),actualFreePinSlice_coeff (m+1) g hg]
  unfold freeTwoPinJoin
  rw [Real.sqrt_mul (by positivity),Complex.ofReal_mul]
  ring

theorem actualTwoFreePinSlice_spectrum (m:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (a b:Site):
    freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a (pinSlice b g)) (pinSlice_l2 (pinSlice b g) a (pinSlice_l2 g b hg)))=
      (↑(Real.sqrt (((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ))):ℂ)•freeTwoPinPartialLp (jointIndexEquiv.symm a) (jointIndexEquiv.symm b)
      (freeTupleSpectrum (actualFreeTupleSeq (m+2) g hg)):=by
  apply mFourierBasis.repr.injective
  rw [map_smul]
  change mFourierBasis.repr (mFourierBasis.repr.symm _)=_
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply lp.ext;funext p
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,freeTwoPinPartialPhysicalCoeff,actualTwoFreePinSlice_coeff]

theorem actualTwoPinProductLowSupport (m:ℕ) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    let v:=freeTupleSpectrum (actualFreeTupleSeq (m+2) (actualPhysicalBallProjection (m+2) (by omega) δ g hg) (actualPhysicalBallL2 (m+2) (by omega) δ g hg))
    ∀ᵐ z:FreeTupleTorus m ∂volume,∀ᵐ qr:TwoPinTorus ∂twoPinHaar,
      δ<physicalMomentumRadius (freeTotalMomentum z+qr.1+qr.2)→twoPinProductSpectrum v (z,qr)=0:=by
  intro v
  have h:=actualFreeLowSupport (m+2) (by omega) δ g hg
  have hm:=MeasurePreserving.symm (freeTwoPinTorusSplit m) (freeTwoPinTorusSplit_MP m)
  have hprod:=hm.quasiMeasurePreserving.ae h
  have hh:∀ᵐ w:FreeTupleTorus m×TwoPinTorus ∂ ((volume:Measure (FreeTupleTorus m)).prod twoPinHaar),
      δ<physicalMomentumRadius (freeTotalMomentum w.1+w.2.1+w.2.2)→twoPinProductSpectrum v w=0:=by
    filter_upwards [hprod] with w hw
    intro hs
    apply hw
    obtain ⟨z,q,r⟩:=w
    rwa [freeTwoPinJoin_total]
  exact Measure.ae_ae_of_ae_prod hh

#print axioms actualTwoFreePinSlice_coeff
#print axioms actualTwoFreePinSlice_spectrum
#print axioms actualTwoPinProductLowSupport
end
end ASEPTwoPin
