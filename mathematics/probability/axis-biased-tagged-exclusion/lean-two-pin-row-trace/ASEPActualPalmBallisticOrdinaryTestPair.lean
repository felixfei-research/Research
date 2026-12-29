import ASEPActualPalmBallisticAdjointCommonGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem ballisticOrdinaryDegreePolynomial (n:ℕ):(2+96*(n:ℝ≥0∞))*(n:ℝ≥0∞)≤98*((n+1:ℕ):ℝ≥0∞)^2:=by
  have hn:(n:ℝ≥0∞)≤((n+1:ℕ):ℝ≥0∞):=by exact_mod_cast Nat.le_succ n
  have h1:(1:ℝ≥0∞)≤((n+1:ℕ):ℝ≥0∞):=by exact_mod_cast Nat.succ_pos n
  calc
    _≤(2*((n+1:ℕ):ℝ≥0∞)+96*((n+1:ℕ):ℝ≥0∞))*((n+1:ℕ):ℝ≥0∞):=
      mul_le_mul' (add_le_add (by simpa using mul_le_mul_left' h1 (2:ℝ≥0∞)) (mul_le_mul_left' hn _)) hn
    _=_:=by ring

theorem actualBallisticOrdinaryBothTestPairBound (n:ℕ) (hn:0<n) (lam t₀ t₁ q α ρ:ℝ)
    (hlam:0<lam) (ht₀:1≤t₀) (ht₁:1≤t₁) (hα:0≤α) (hq:1≤q) (v:Fin 2→ℝ)
    (a b:Site) (hab:neighbor a b) (shift:Fin 2→ℤ) (hshift:∃j:Fin 2,shift=Pi.single j 1∨shift= -(Pi.single j 1))
    (u c:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0) (hc:∀B,B.card≠n+1→c B=0):
    let x:ℝ:=(n:ℝ)+1
    let y:ℝ:=(n+1:ℕ)+1
    let w₀:=x^(-q)
    let w₁:=y^(-q)
    let H₀:=actualBallisticTestCloud n hn lam t₀ w₀ α ρ hlam ht₀ hα v u
    let H₁:=actualBallisticTestCloud (n+1) (by omega) lam t₁ w₁ α ρ hlam ht₁ hα v c
    let Z₀:=actualDegreeBallisticZ n hn lam t₀ w₀ α ρ 8 hlam ht₀ v u
    let Z₁:=actualDegreeBallisticZ (n+1) (by omega) lam t₁ w₁ α ρ 8 hlam ht₁ v c
    let K:=98*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
    ENNReal.ofReal (‖actualOrdinaryPinDeltaPair a b shift u H₁‖^2)≤K*complexExchangeEnergy n u*Z₁ ∧
      ENNReal.ofReal (‖actualOrdinaryPinDeltaPair a b shift H₀ c‖^2)≤K*complexExchangeEnergy (n+1) c*Z₀:=by
  intro x y w₀ w₁ H₀ H₁ Z₀ Z₁ K
  have hH₀:=actualBallisticTestHomogeneous n hn lam t₀ w₀ α ρ hlam ht₀ hα v u
  have hH₁:=actualBallisticTestHomogeneous (n+1) (by omega) lam t₁ w₁ α ρ hlam ht₁ hα v c
  have hx:0≤x:=by unfold x;positivity
  have hxy:x≤y:=by unfold x y;push_cast;linarith
  have hpoly: (2+96*(n:ℝ≥0∞))*(n:ℝ≥0∞)≤98*ENNReal.ofReal (x^2):=by
    rw [ENNReal.ofReal_pow hx,show x=((n+1:ℕ):ℝ) by unfold x;push_cast;ring,ENNReal.ofReal_natCast]
    exact ballisticOrdinaryDegreePolynomial n
  have h₀:=actualBallisticWeightedTestEnergyBound n hn lam t₀ q α ρ 2 hlam ht₀ hα (by norm_num;exact hq) v u
  have h₁:=actualBallisticWeightedTestEnergyBound (n+1) (by omega) lam t₁ q α ρ 2 hlam ht₁ hα (by norm_num;exact hq) v c
  change ENNReal.ofReal (x^2)*complexExchangeEnergy n H₀≤_ at h₀
  change ENNReal.ofReal (y^2)*complexExchangeEnergy (n+1) H₁≤_ at h₁
  constructor
  · apply (actualOrdinaryPinDeltaPairBound n a b hab shift hshift u H₁ hu hH₁).trans
    calc
      _=((2+96*(n:ℝ≥0∞))*(n:ℝ≥0∞))*complexExchangeEnergy n u*complexExchangeEnergy (n+1) H₁:=by ac_rfl
      _≤(98*ENNReal.ofReal (x^2))*complexExchangeEnergy n u*complexExchangeEnergy (n+1) H₁:=mul_le_mul_right' (mul_le_mul_right' hpoly _) _
      _=98*complexExchangeEnergy n u*(ENNReal.ofReal (x^2)*complexExchangeEnergy (n+1) H₁):=by ac_rfl
      _≤98*complexExchangeEnergy n u*(ENNReal.ofReal (y^2)*complexExchangeEnergy (n+1) H₁):=mul_le_mul_left' (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx hxy _)) _) _
      _≤98*complexExchangeEnergy n u*(ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)*Z₁):=mul_le_mul_left' h₁ _
      _=_:=by unfold K;ac_rfl
  · apply (actualOrdinaryPinDeltaPairBound n a b hab shift hshift H₀ c hH₀ hc).trans
    calc
      _=((2+96*(n:ℝ≥0∞))*(n:ℝ≥0∞))*complexExchangeEnergy (n+1) c*complexExchangeEnergy n H₀:=by ac_rfl
      _≤(98*ENNReal.ofReal (x^2))*complexExchangeEnergy (n+1) c*complexExchangeEnergy n H₀:=mul_le_mul_right' (mul_le_mul_right' hpoly _) _
      _=98*complexExchangeEnergy (n+1) c*(ENNReal.ofReal (x^2)*complexExchangeEnergy n H₀):=by ac_rfl
      _≤98*complexExchangeEnergy (n+1) c*(ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)*Z₀):=mul_le_mul_left' h₀ _
      _=_:=by unfold K;ac_rfl

#print axioms ballisticOrdinaryDegreePolynomial
#print axioms actualBallisticOrdinaryBothTestPairBound
end
end ASEPTwoPin
