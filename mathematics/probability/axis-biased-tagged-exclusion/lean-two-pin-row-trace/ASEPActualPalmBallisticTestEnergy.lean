import ASEPActualPalmBallisticTestCloud
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualFiberMassScale (n:ℕ) (c:ℂ) (f:Finset Site→ℂ):
    actualFiberMass n (fun B=>c*f B)=ENNReal.ofReal (‖c‖^2)*actualFiberMass n f:=by
  unfold actualFiberMass
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr;intro A
  rw [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]

theorem actualFiberEnergyScale (n:ℕ) (c:ℂ) (f:Finset Site→ℂ):
    actualFiberEnergy n (fun B=>c*f B)=ENNReal.ofReal (‖c‖^2)*actualFiberEnergy n f:=by
  unfold actualFiberEnergy
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr;intro A
  unfold fullMarkedMass
  split_ifs
  · unfold markedNorm
    rw [←mul_sub,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  · simp

theorem actualReferenceFiberAuxEnergyScale (n:ℕ) (lam t:ℝ) (c:ℂ) (f:Finset Site→ℂ):
    actualReferenceFiberAuxEnergy n lam t (fun B=>c*f B)=‖c‖^2*actualReferenceFiberAuxEnergy n lam t f:=by
  unfold actualReferenceFiberAuxEnergy
  rw [actualFiberMassScale,actualFiberEnergyScale,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
  ring

theorem actualBallisticTestCloudAuxEnergy (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let H:=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u
    let d:=actualReferenceFiberDrift ρ v
    let Ψ:=fun z=>w*|d z|^α
    ∀ᵐ z:UnitTorus2 ∂volume,
      actualReferenceFiberAuxEnergy n lam t (actualReferenceFiberOfSpectrum n hn H (actualReferenceVecL2 H) z)=
      (Ψ z)^2*((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z)):=by
  intro inv g H d Ψ
  filter_upwards [actualBallisticTestCloudFiber n hn lam t w α ρ hlam ht hα v u] with z hz
  have he:actualReferenceFiberOfSpectrum n hn H (actualReferenceVecL2 H) z=(fun B=>-Complex.I*((d z*(Ψ z)^2:ℝ):ℂ)*g z B):=funext hz
  rw [he,actualReferenceFiberAuxEnergyScale,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

theorem actualBallisticTestCloudExactPairing (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    let H:=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let h:=fun z=>actualReferenceFiberOfSpectrum n hn H (actualReferenceVecL2 H) z
    let D:=actualPalmMergedOrdinaryDriftCloud ρ v u
    let dU:=fun z=>actualReferenceFiberOfSpectrum n hn D (actualReferenceVecL2 D) z
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let d:=actualReferenceFiberDrift ρ v
    let Ψ:=fun z=>w*|d z|^α
    ∀ᵐ z:UnitTorus2 ∂volume,
      (actualReferenceFiberMassInner n (h z) (fun B=>(lam:ℂ)*f z B)).re=0 ∧
      (actualReferenceFiberMassInner n (h z) (fun B=> -dU z B)).re=
        (d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z):=by
  intro H f h D dU inv g d Ψ
  filter_upwards [actualBallisticTestCloudFiber n hn lam t w α ρ hlam ht hα v u,
    actualReferenceFiberMergedDrift n hn ρ v u,actualPhysicalBallisticFiberTestExact n hn lam t w α ρ hlam ht v u] with z hz1 hz2 hz3
  have he:h z=(fun B=>-Complex.I*((d z*(Ψ z)^2:ℝ):ℂ)*g z B):=funext hz1
  have hd:(fun B=> -dU z B)=(fun B=> -Complex.I*(d z:ℂ)*f z B):=by
    funext B
    unfold dU D
    rw [hz2 B]
    ring
  rw [he,hd]
  exact hz3

#print axioms actualFiberMassScale
#print axioms actualFiberEnergyScale
#print axioms actualReferenceFiberAuxEnergyScale
#print axioms actualBallisticTestCloudAuxEnergy
#print axioms actualBallisticTestCloudExactPairing
end
end ASEPTwoPin
