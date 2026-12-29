import ASEPActualPalmBallisticOrdinaryGlobalTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBallisticAdjacentPolynomialTest (n:ℕ) (hn:0<n) (lam t₀ t₁ q α ρ:ℝ) (r:ℕ) (L:ℝ≥0∞)
    (hlam:0<lam) (ht₀:1≤t₀) (ht₁:1≤t₁) (hα:0≤α) (hq:(r:ℝ)/2≤q) (v:Fin 2→ℝ)
    (F:GlobalCloudL2→GlobalCloudL2→ℂ)
    (hF:∀u c:GlobalCloudL2,(∀B,B.card≠n→u B=0)→(∀B,B.card≠n+1→c B=0)→
       ENNReal.ofReal (‖F u c‖^2)≤L*((n+1:ℕ):ℝ≥0∞)^r*complexExchangeEnergy n u*complexExchangeEnergy (n+1) c)
    (u c:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0) (hc:∀B,B.card≠n+1→c B=0):
    let x:ℝ:=(n:ℝ)+1
    let y:ℝ:=(n+1:ℕ)+1
    let w₀:=x^(-q)
    let w₁:=y^(-q)
    let H₀:=actualBallisticTestCloud n hn lam t₀ w₀ α ρ hlam ht₀ hα v u
    let H₁:=actualBallisticTestCloud (n+1) (by omega) lam t₁ w₁ α ρ hlam ht₁ hα v c
    let Z₀:=actualDegreeBallisticZ n hn lam t₀ w₀ α ρ 8 hlam ht₀ v u
    let Z₁:=actualDegreeBallisticZ (n+1) (by omega) lam t₁ w₁ α ρ 8 hlam ht₁ v c
    let K:=L*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
    ENNReal.ofReal (‖F u H₁‖^2)≤K*complexExchangeEnergy n u*Z₁ ∧
      ENNReal.ofReal (‖F H₀ c‖^2)≤K*complexExchangeEnergy (n+1) c*Z₀:=by
  intro x y w₀ w₁ H₀ H₁ Z₀ Z₁ K
  have hH₀:=actualBallisticTestHomogeneous n hn lam t₀ w₀ α ρ hlam ht₀ hα v u
  have hH₁:=actualBallisticTestHomogeneous (n+1) (by omega) lam t₁ w₁ α ρ hlam ht₁ hα v c
  have hx:0≤x:=by unfold x;positivity
  have hxy:x≤y:=by unfold x y;push_cast;linarith
  have hpoly:((n+1:ℕ):ℝ≥0∞)^r=ENNReal.ofReal (x^r):=by
    rw [ENNReal.ofReal_pow hx,show x=((n+1:ℕ):ℝ) by unfold x;push_cast;ring,ENNReal.ofReal_natCast]
  have h₀:=actualBallisticWeightedTestEnergyBound n hn lam t₀ q α ρ r hlam ht₀ hα hq v u
  have h₁:=actualBallisticWeightedTestEnergyBound (n+1) (by omega) lam t₁ q α ρ r hlam ht₁ hα hq v c
  change ENNReal.ofReal (x^r)*complexExchangeEnergy n H₀≤_ at h₀
  change ENNReal.ofReal (y^r)*complexExchangeEnergy (n+1) H₁≤_ at h₁
  constructor
  · apply (hF u H₁ hu hH₁).trans
    rw [hpoly]
    calc
      _=L*complexExchangeEnergy n u*(ENNReal.ofReal (x^r)*complexExchangeEnergy (n+1) H₁):=by ac_rfl
      _≤L*complexExchangeEnergy n u*(ENNReal.ofReal (y^r)*complexExchangeEnergy (n+1) H₁):=mul_le_mul_left' (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx hxy _)) _) _
      _≤L*complexExchangeEnergy n u*(ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)*Z₁):=mul_le_mul_left' h₁ _
      _=_:=by unfold K;ac_rfl
  · apply (hF H₀ c hH₀ hc).trans
    rw [hpoly]
    calc
      _=L*complexExchangeEnergy (n+1) c*(ENNReal.ofReal (x^r)*complexExchangeEnergy n H₀):=by ac_rfl
      _≤L*complexExchangeEnergy (n+1) c*(ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)*Z₀):=mul_le_mul_left' h₀ _
      _=_:=by unfold K;ac_rfl

#print axioms actualBallisticAdjacentPolynomialTest
end
end ASEPTwoPin
