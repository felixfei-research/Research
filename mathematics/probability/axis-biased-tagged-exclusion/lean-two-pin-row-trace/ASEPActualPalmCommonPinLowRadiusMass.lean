import ASEPActualPalmCommonPinDriftLogCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualCommonLowRadiusMass (n:ℕ) (hn:0<n) (r ρ:ℝ) (v:Fin 2→ℝ)
    (u:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2):ℝ≥0∞:=
  ∫⁻ z:UnitTorus2 in {z|physicalMomentumRadius z≤r},
      ENNReal.ofReal ((actualReferenceFiberDrift ρ v z)^2*
        (Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2)*
          actualFiberMass n (actualReferenceFiberOfSpectrum n hn u hu z)

theorem actualCommonLowRadiusMassBoundedCutoff (n:ℕ) (hn:0<n) (r ρ:ℝ) (v:Fin 2→ℝ)
    (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (u:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2):
    actualCommonLowRadiusMass n hn r ρ v (actualPhysicalBoundedMultiplier n hn p hp hb u hu)
        (actualPhysicalBoundedMultiplierL2 n hn p hp hb u hu)≤
      actualCommonLowRadiusMass n hn r ρ v u hu:=by
  unfold actualCommonLowRadiusMass
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (s:={z:UnitTorus2|physicalMomentumRadius z≤r})
    (actualReferenceFiberMultiplierMassLe n hn p hp hb u hu)] with z hz
  exact mul_le_mul_left' hz _

theorem actualCommonLowParentDriftMass (n:ℕ) (hn:0<n) (r ρ:ℝ) (v:Fin 2→ℝ)
    (u:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2):
    let U:=actualPhysicalBallProjection n hn r u hu
    let hU:=actualPhysicalBallL2 n hn r u hu
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal ((parentDriftMultiplier ρ v z)^2*
      (parentRadiusLog z)^2*‖freeTupleSpectrum (actualFreeTupleSeq n U hU) z‖^2))≤actualCommonLowRadiusMass n hn r ρ v u hu:=by
  intro U hU
  rw [actualFreeDriftLogMassExact n hn ρ v U hU]
  let S: Set UnitTorus2:={z|physicalMomentumRadius z≤r}
  have hS:MeasurableSet S:=measurableSet_le physicalMomentumRadius_continuous.measurable measurable_const
  let f:=fun z:UnitTorus2=>ENNReal.ofReal ((actualReferenceFiberDrift ρ v z)^2*
        (Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2)*actualFiberMass n (actualReferenceFiberOfSpectrum n hn u hu z)
  change _≤∫⁻ z in S,f z
  rw [←lintegral_indicator hS]
  apply lintegral_mono_ae
  filter_upwards [actualReferenceFiberBallMassLe n hn r u hu] with z hz
  by_cases hr:physicalMomentumRadius z≤r
  · rw [if_pos hr] at hz
    rw [Set.indicator_of_mem (show z∈S from hr)]
    exact mul_le_mul_left' hz _
  · rw [if_neg hr] at hz
    rw [Set.indicator_of_notMem (show z∉S from hr)]
    exact (mul_le_mul_left' hz _).trans_eq (mul_zero _)

theorem actualCommonLowRadiusBallistic (n:ℕ) (hn:0<n) (lam t w alpha r ρ:ℝ)
    (hlam:0<lam) (ht:1≤t) (hw:0<w) (ha:0<alpha) (ha1:alpha<1) (hr:0≤r)
    (v:Fin 2→ℝ) (u:FiberPairLp):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let x:=fun z=>|actualReferenceFiberDrift ρ v z|
    let A:=fun z=>actualReferenceFiberPaperEnergy n lam (f z)
    let Z:=fun z=>w*(x z)^(1+alpha)*Real.sqrt (actualReferenceFiberAuxEnergy n lam t (g z))
    let S:Set UnitTorus2:={z|physicalMomentumRadius z≤r}
    actualCommonLowRadiusMass n hn r ρ v u (actualReferenceVecL2 u)≤
      ENNReal.ofReal (Real.sqrt t/w*(((|ρ| * ∑j:Fin 2,|v j|)^(1-alpha))*r^((1-alpha)/2)*lowDriftLogConstant (1-alpha) (n+1))) *
      (∫⁻ z:UnitTorus2 in S,ENNReal.ofReal (A z))^(1/2:ℝ) *
      (∫⁻ z:UnitTorus2 in S,ENNReal.ofReal ((Z z)^2))^(1/2:ℝ):=by
  intro inv f g x A Z S
  have h:=actualReferencePhysicalBallisticIntegratedLow n hn lam t w alpha ρ r hlam ht hw ha ha1 hr v u
  apply le_trans _ h
  unfold actualCommonLowRadiusMass
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (s:=S) (actualReferenceSpectrum_finite n hn u)] with z hz
  change ENNReal.ofReal ((actualReferenceFiberDrift ρ v z)^2*
        (Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2)*actualFiberMass n (f z)≤
    ENNReal.ofReal ((x z)^2*(Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2*(actualFiberMass n (f z)).toReal)
  unfold x
  rw [sq_abs,ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),ENNReal.ofReal_toReal hz.1]

#print axioms actualCommonLowRadiusMassBoundedCutoff
#print axioms actualCommonLowParentDriftMass
#print axioms actualCommonLowRadiusBallistic
end
end ASEPTwoPin
