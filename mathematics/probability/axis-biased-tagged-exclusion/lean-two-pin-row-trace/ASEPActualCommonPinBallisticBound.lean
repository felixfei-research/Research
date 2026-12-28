import ASEPActualFreeDriftLogMassExact
import ASEPActualReferencePhysicalBallisticFull
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1800000

theorem actualFreeDriftLogBallisticBound (n:ℕ) (hn:0<n) (lam t w alpha ρ δ:ℝ)
    (hlam:0<lam) (ht:1≤t) (hw:0<w) (ha:0<alpha) (ha1:alpha<1) (hδ:0<δ)
    (v:Fin 2→ℝ) (u:FiberPairLp):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let x:=fun z=>|actualReferenceFiberDrift ρ v z|
    let A:=fun z=>actualReferenceFiberPaperEnergy n lam (f z)
    let Z:=fun z=>w*(x z)^(1+alpha)*Real.sqrt (actualReferenceFiberAuxEnergy n lam t (g z))
    let S:Set UnitTorus2:={z|physicalMomentumRadius z≤δ}
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal ((parentDriftMultiplier ρ v z)^2*
      (parentRadiusLog z)^2*‖freeTupleSpectrum (actualFreeTupleSeq n u (actualReferenceVecL2 u)) z‖^2))≤
      ENNReal.ofReal (Real.sqrt t/w*(((|ρ| * ∑j:Fin 2,|v j|)^(1-alpha))*δ^((1-alpha)/2)*lowDriftLogConstant (1-alpha) (n+1))) *
      (∫⁻ z:UnitTorus2 in S,ENNReal.ofReal (A z))^(1/2:ℝ) *
      (∫⁻ z:UnitTorus2 in S,ENNReal.ofReal ((Z z)^2))^(1/2:ℝ) +
      ENNReal.ofReal ((Real.pi^2/2)*(n:ℝ)*(|ρ| *(∑j:Fin 2,|v j|))^2*(Real.log (2+((n+1:ℕ):ℝ)/δ))^2)*
      complexExchangeEnergy n u:=by
  intro inv f g x A Z S
  rw [actualFreeDriftLogMassExact n hn ρ v u (actualReferenceVecL2 u)]
  let L:=fun z=>ENNReal.ofReal ((x z)^2*(Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2*(actualFiberMass n (f z)).toReal)
  have he: (∫⁻ z:UnitTorus2,ENNReal.ofReal ((actualReferenceFiberDrift ρ v z)^2*
      (Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2)*actualFiberMass n (f z))=∫⁻ z,L z:=by
    apply lintegral_congr_ae
    filter_upwards [actualReferenceSpectrum_finite n hn u] with z hz
    unfold L x
    rw [sq_abs,ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),ENNReal.ofReal_toReal hz.1]
  change (∫⁻ z,ENNReal.ofReal ((actualReferenceFiberDrift ρ v z)^2*
      (Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2)*actualFiberMass n (f z))≤_
  rw [he]
  have hS:MeasurableSet S:=measurableSet_le physicalMomentumRadius_continuous.measurable measurable_const
  rw [←lintegral_add_compl L hS]
  have hs:Sᶜ={z|δ<physicalMomentumRadius z}:=by ext z;simp [S,not_le]
  rw [hs]
  exact add_le_add (actualReferencePhysicalBallisticIntegratedLow n hn lam t w alpha ρ δ hlam ht hw ha ha1 hδ.le v u)
    (actualReferencePhysicalBallisticIntegratedHigh n hn ρ δ hδ v u)

theorem actualCommonPinBallisticBound (n:ℕ) (hn:0<n) (lam t w alpha ρ δ:ℝ)
    (hlam:0<lam) (ht:1≤t) (hw:0<w) (ha:0<alpha) (ha1:alpha<1) (hδ:0<δ)
    (v:Fin 2→ℝ) (u:FiberPairLp) (a:Site) (child:Finset Site→ℂ)
    (hc:Summable fun B=>‖child B‖^2) (hE:complexExchangeEnergy (n+1) child≠⊤):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let x:=fun z=>|actualReferenceFiberDrift ρ v z|
    let A:=fun z=>actualReferenceFiberPaperEnergy n lam (f z)
    let Z:=fun z=>w*(x z)^(1+alpha)*Real.sqrt (actualReferenceFiberAuxEnergy n lam t (g z))
    let S:Set UnitTorus2:={z|physicalMomentumRadius z≤δ}
    let G:=freeTupleSpectrum (actualFreeTupleSeq n (pinSlice a child) (pinSlice_l2 child a hc))
    ENNReal.ofReal (‖inner ℂ G (parentDriftLp n ρ v (freeTupleSpectrum (actualFreeTupleSeq n u (actualReferenceVecL2 u))))‖^2)≤
      (ENNReal.ofReal (Real.sqrt t/w*(((|ρ| * ∑j:Fin 2,|v j|)^(1-alpha))*δ^((1-alpha)/2)*lowDriftLogConstant (1-alpha) (n+1))) *
      (∫⁻ z:UnitTorus2 in S,ENNReal.ofReal (A z))^(1/2:ℝ) *
      (∫⁻ z:UnitTorus2 in S,ENNReal.ofReal ((Z z)^2))^(1/2:ℝ) +
      ENNReal.ofReal ((Real.pi^2/2)*(n:ℝ)*(|ρ| *(∑j:Fin 2,|v j|))^2*(Real.log (2+((n+1:ℕ):ℝ)/δ))^2)*
      complexExchangeEnergy n u)*
      (16*((n+1:ℕ):ℝ≥0∞)*16*((36000*((n+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (n+1) child)):=by
  intro inv f g x A Z S G
  exact (actualCommonPinRadiusPairing n ρ v a _ child hc hE).trans
    (mul_le_mul_right' (actualFreeDriftLogBallisticBound n hn lam t w alpha ρ δ hlam ht hw ha ha1 hδ v u) _)

#print axioms actualCommonPinBallisticBound
#print axioms actualFreeDriftLogBallisticBound
end
end ASEPTwoPin
