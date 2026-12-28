import ASEPActualTwoPinUnrestrictedScalarKernel
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : IsProbabilityMeasure twoPinHaar:=by unfold twoPinHaar;infer_instance

theorem actualTwoPinUnrestrictedWeightedPointwise (m:ℕ) (k l:Fin 2→ℤ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    let v:=freeTupleSpectrum (actualFreeTupleSeq (m+2) g hg)
    ∀ᵐ z:FreeTupleTorus m ∂volume,ENNReal.ofReal (‖freeTwoPinPartialSpectrum k l v z‖^2)≤
      ENNReal.ofReal (15*Real.log (2+((m+2:ℕ):ℝ)))*
      (∫⁻ qr:TwoPinTorus,ENNReal.ofReal (twoPinParentWeight z qr*‖twoPinProductSpectrum v (z,qr)‖^2) ∂twoPinHaar):=by
  intro v
  have hI:Integrable (freeTwoPinMode k l v) ((volume:Measure (FreeTupleTorus m)).prod twoPinHaar):=
    (freeTwoPinMode_memLp k l v).integrable (by norm_num)
  filter_upwards [hI.prod_right_ae] with z hz
  let s:Set TwoPinTorus:=Set.univ
  let a:=fun qr:TwoPinTorus=> freeTwoPinMode k l v (z,qr)
  let w:=twoPinParentPositiveWeight z
  have hsm:MeasurableSet s:=MeasurableSet.univ
  have hcs:=twoPinWeightedCauchy twoPinHaar s a w hz.restrict (twoPinParentPositiveWeight_measurable z).aemeasurable (twoPinParentPositiveWeight_pos z)
  have he:freeTwoPinPartialSpectrum k l v z=∫ qr:TwoPinTorus in s,a qr ∂twoPinHaar:=by
    unfold freeTwoPinPartialSpectrum s a
    rw [Measure.restrict_univ]
  have h1:(∫⁻ qr:TwoPinTorus in s,ENNReal.ofReal (w qr*‖a qr‖^2) ∂twoPinHaar)=
      ∫⁻ qr:TwoPinTorus in s,ENNReal.ofReal (twoPinParentWeight z qr*‖twoPinProductSpectrum v (z,qr)‖^2) ∂twoPinHaar:=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae twoPinHaar_ae_positive (s:=s)] with qr hq
    unfold w twoPinParentPositiveWeight a freeTwoPinMode
    rw [if_pos hq,norm_mul,norm_mul,mFourier_point_norm,mFourier_point_norm,one_mul,one_mul]
  have h2:(∫⁻ qr:TwoPinTorus in s,ENNReal.ofReal ((w qr)⁻¹) ∂twoPinHaar)≤
      ENNReal.ofReal (15*Real.log (2+((m+2:ℕ):ℝ))):=by
    have heq:(∫⁻ qr:TwoPinTorus in s,ENNReal.ofReal ((w qr)⁻¹) ∂twoPinHaar)=
      ∫⁻ qr:TwoPinTorus,twoPinUnrestrictedKernel (m+2) (freeTotalMomentum z) (freeTupleSymbol z) qr.1 qr.2 ∂twoPinHaar:=by
      unfold s
      rw [Measure.restrict_univ]
      apply lintegral_congr_ae
      filter_upwards [twoPinHaar_ae_positive] with qr hq
      unfold w twoPinParentPositiveWeight twoPinParentWeight twoPinUnrestrictedKernel
      rw [if_pos hq,inv_div]
    rw [heq]
    unfold twoPinHaar
    change (∫⁻ qr:TwoPinTorus,Function.uncurry (twoPinUnrestrictedKernel (m+2) (freeTotalMomentum z) (freeTupleSymbol z)) qr ∂((volume:Measure UnitTorus2).prod volume))≤_
    rw [lintegral_prod _ (twoPinUnrestrictedKernel_measurable _ _ _).aemeasurable]
    exact actualTwoPinUnrestrictedScalarKernel _ _ _ (by unfold freeTupleSymbol;positivity)
  rw [←he,h1] at hcs
  apply hcs.trans
  rw [mul_comm]
  exact mul_le_mul' h2 (lintegral_mono' Measure.restrict_le_self le_rfl)

#print axioms actualTwoPinUnrestrictedWeightedPointwise
end
end ASEPTwoPin
