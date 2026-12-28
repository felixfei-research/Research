import ASEPActualAdjointPinRadiusMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

theorem actualReferencePhysicalWeightedDualRadius (n:ℕ) (hn:0<n) (lam t α ρ w:ℝ)
    (hlam:0<lam) (ht:1≤t) (hα:0<α) (v:Fin 2→ℝ) (u:FiberPairLp):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    (∫⁻ z:UnitTorus2,ENNReal.ofReal ((w*|actualReferenceFiberDrift ρ v z|^(1+α)*Real.sqrt
      (actualReferenceFiberAuxEnergy n lam t (g z)))^2))≤
      ENNReal.ofReal (w^2*(|ρ| *(∑j:Fin 2,|v j|))^(2+2*α)*(2*Real.pi^2*(n:ℝ)/t))*
      (∫⁻ z:UnitTorus2,ENNReal.ofReal ((physicalMomentumRadius z)^(2*α))*actualFiberMass n (f z)):=by
  intro inv f g
  let s:=|ρ| *(∑j:Fin 2,|v j|)
  let K:=w^2*s^(2+2*α)*(2*Real.pi^2*(n:ℝ)/t)
  have hK:0≤K:=by unfold K s;positivity
  change (∫⁻ z:UnitTorus2,ENNReal.ofReal ((w*|actualReferenceFiberDrift ρ v z|^(1+α)*Real.sqrt
      (actualReferenceFiberAuxEnergy n lam t (g z)))^2))≤
        ENNReal.ofReal K*(∫⁻ z:UnitTorus2,ENNReal.ofReal ((physicalMomentumRadius z)^(2*α))*actualFiberMass n (f z))
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [actualReferencePhysicalDualRadiusBound n hn lam t hlam ht u,actualReferenceSpectrum_finite n hn u] with z hb hf
  let x:=|actualReferenceFiberDrift ρ v z|
  let R:=physicalMomentumRadius z
  let B:=actualReferenceFiberAuxEnergy n lam t (g z)
  let M:=(actualFiberMass n (f z)).toReal
  have hB:0≤B:=by unfold B actualReferenceFiberAuxEnergy;positivity
  have hR:0≤R:=Real.sqrt_nonneg _
  have hs:0≤s:=by unfold s;positivity
  have hx:0≤x:=abs_nonneg _
  have hdx:x≤s*R:=actualReferenceFiberDrift_radius ρ v z
  have hpow:x^(2+2*α)≤s^(2+2*α)*R^(2+2*α):=by
    rw [←Real.mul_rpow hs hR]
    exact Real.rpow_le_rpow hx hdx (by positivity)
  have hpr:R^(2+2*α)=R^2*R^(2*α):=by
    rw [Real.rpow_add' hR (by positivity:2+2*α≠0),Real.rpow_two]
  have hxp:(x^(1+α))^2=x^(2+2*α):=by
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul hx]
    congr 1;ring
  change ENNReal.ofReal ((w*x^(1+α)*Real.sqrt B)^2)≤ENNReal.ofReal K*(ENNReal.ofReal (R^(2*α))*actualFiberMass n (f z))
  rw [←ENNReal.ofReal_toReal hf.1,←ENNReal.ofReal_mul (Real.rpow_nonneg hR _),←ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow,mul_pow,Real.sq_sqrt hB,hxp]
  change w^2*x^(2+2*α)*B≤K*(R^(2*α)*M)
  calc
    _≤w^2*(s^(2+2*α)*R^(2+2*α))*B:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) hB
    _=w^2*s^(2+2*α)*R^(2*α)*(R^2*B):=by rw [hpr];ring
    _≤w^2*s^(2+2*α)*R^(2*α)*((2*Real.pi^2*(n:ℝ)/t)*M):=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _=_:=by unfold K;ring

theorem actualAdjointPinGraphBound (n:ℕ) (hn:0<n) (lam t α ρ w:ℝ)
    (hlam:0<lam) (ht:1≤t) (hα:0<α) (v:Fin 2→ℝ) (a:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (n+1) g≠⊤):
    let u:=actualPinSliceVec a g hg
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    (∫⁻ z:UnitTorus2,ENNReal.ofReal ((w*|actualReferenceFiberDrift ρ v z|^(1+α)*Real.sqrt
      (actualReferenceFiberAuxEnergy n lam t (actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z)))^2))≤
      ENNReal.ofReal (w^2*(|ρ| *(∑j:Fin 2,|v j|))^(2+2*α)*(2*Real.pi^2*(n:ℝ)/t))*
      (ENNReal.ofReal (adjointRadiusConstant α (n+1))*
        ((n+1:ℕ)*16*((36000*((n+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (n+1) g))):=by
  intro u inv
  exact (actualReferencePhysicalWeightedDualRadius n hn lam t α ρ w hlam ht hα v u).trans
    (mul_le_mul_left' (actualPinRadiusMassPhysical n hn α hα a g hg hE) _)

#print axioms actualReferencePhysicalWeightedDualRadius
#print axioms actualAdjointPinGraphBound
end
end ASEPTwoPin
