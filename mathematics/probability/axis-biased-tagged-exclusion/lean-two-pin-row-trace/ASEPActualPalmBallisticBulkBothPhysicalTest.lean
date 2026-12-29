import ASEPActualPalmBallisticZDensity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

set_option maxHeartbeats 1800000 in
theorem actualBallisticBulkBothPhysicalTest (n:ℕ) (hn:0<n) (lam t₀ t₁ q α ρ:ℝ)
    (hlam:0<lam) (ht₀:1≤t₀) (ht₁:1≤t₁) (hα:0<α) (hq:2≤q)
    (v:Fin 2→ℝ) (b:Site) (hb:b≠(0,0)) (hbN:neighbor (0,0) b) (u c:GlobalCloudL2):
    let w₀:=((n:ℝ)+1)^(-q)
    let w₁:=((n+1:ℕ)+1:ℝ)^(-q)
    let H₀:=actualBallisticTestCloud n hn lam t₀ w₀ α ρ hlam ht₀ hα.le v u
    let H₁:=actualBallisticTestCloud (n+1) (by omega) lam t₁ w₁ α ρ hlam ht₁ hα.le v c
    let Z₀:=actualDegreeBallisticZ n hn lam t₀ w₀ α ρ 8 hlam ht₀ v u
    let Z₁:=actualDegreeBallisticZ (n+1) (by omega) lam t₁ w₁ α ρ 8 hlam ht₁ v c
    let K:=ENNReal.ofReal (70400*ballisticBulkLogConstant α (driftSpeed ρ v))
    ENNReal.ofReal (‖actualBulkPhysicalPairing n b u H₁‖^2)≤K*complexExchangeEnergy n u*Z₁ ∧
      ENNReal.ofReal (‖actualBulkPhysicalPairing n b H₀ c‖^2)≤K*complexExchangeEnergy (n+1) c*Z₀:=by
  intro w₀ w₁ H₀ H₁ Z₀ Z₁ K
  let E₀:=fun z:UnitTorus2=>actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)
  let E₁:=fun z:UnitTorus2=>actualFiberEnergy (n+1) (actualReferenceFiberOfSpectrum (n+1) (by omega) c (actualReferenceVecL2 c) z)
  let Y₀:=actualBallisticZDensity n hn lam t₀ w₀ α ρ hlam ht₀ v u
  let Y₁:=actualBallisticZDensity (n+1) (by omega) lam t₁ w₁ α ρ hlam ht₁ v c
  let P₀:=fun z:UnitTorus2=>actualBulkFiberPair n b (actualReferenceFiberOfSpectrum n hn H₀ (actualReferenceVecL2 H₀) z)
    (actualReferenceFiberOfSpectrum (n+1) (by omega) c (actualReferenceVecL2 c) z)
  let P₁:=fun z:UnitTorus2=>actualBulkFiberPair n b (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)
    (actualReferenceFiberOfSpectrum (n+1) (by omega) H₁ (actualReferenceVecL2 H₁) z)
  have he₀:AEMeasurable E₀ volume:=actualReferenceFiberEnergy_measurable n hn u (actualReferenceVecL2 u)
  have he₁:AEMeasurable E₁ volume:=actualReferenceFiberEnergy_measurable (n+1) (by omega) c (actualReferenceVecL2 c)
  have hy₀:AEMeasurable Y₀ volume:=actualBallisticZDensity_measurable n hn lam t₀ w₀ α ρ hlam ht₀ v u
  have hy₁:AEMeasurable Y₁ volume:=actualBallisticZDensity_measurable (n+1) (by omega) lam t₁ w₁ α ρ hlam ht₁ v c
  have hl:=actualBallisticBulkBothFiberTest n hn lam t₀ t₁ q α ρ hlam ht₀ ht₁ hα hq v b hb hbN u c
  have hp₁:∀ᵐ z:UnitTorus2 ∂volume,ENNReal.ofReal (‖P₁ z‖^2)≤K*E₀ z*Y₁ z:=hl.mono (fun _ h=>h.1)
  have hp₀:∀ᵐ z:UnitTorus2 ∂volume,ENNReal.ofReal (‖P₀ z‖^2)≤K*E₁ z*Y₀ z:=hl.mono (fun _ h=>h.2)
  constructor
  · rw [actualBulkPhysicalDirectIntegral n hn b hb hbN u H₁ (actualReferenceVecL2 u) (actualReferenceVecL2 H₁) (actualPalmReferenceEnergyFinite n u)]
    change ENNReal.ofReal (‖∫z:UnitTorus2,P₁ z‖^2)≤_
    have h:=ballisticIntegralPairCauchy K E₀ Y₁ P₁ he₀ hy₁ hp₁
    unfold E₀ Y₁ at h
    rw [actualReferenceEnergyDirectIntegral,actualBallisticZDensity_integral (n+1) (by omega) lam t₁ w₁ α ρ hlam ht₁ hα.le v c] at h
    exact h
  · rw [actualBulkPhysicalDirectIntegral n hn b hb hbN H₀ c (actualReferenceVecL2 H₀) (actualReferenceVecL2 c) (actualPalmReferenceEnergyFinite n H₀)]
    change ENNReal.ofReal (‖∫z:UnitTorus2,P₀ z‖^2)≤_
    have h:=ballisticIntegralPairCauchy K E₁ Y₀ P₀ he₁ hy₀ hp₀
    unfold E₁ Y₀ at h
    rw [actualReferenceEnergyDirectIntegral,actualBallisticZDensity_integral n hn lam t₀ w₀ α ρ hlam ht₀ hα.le v u] at h
    exact h

#print axioms actualBallisticBulkBothPhysicalTest
end
end ASEPTwoPin
