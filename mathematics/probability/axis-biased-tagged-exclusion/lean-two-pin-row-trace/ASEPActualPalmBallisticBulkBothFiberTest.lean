import ASEPActualPalmBallisticBulkFiberPairLog
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBallisticBulkCoefficientUniform (n:ℕ) (q α ρ:ℝ) (hq:2≤q) (hα:0<α) (v:Fin 2→ℝ) (z:UnitTorus2)
    (hr:0<physicalMomentumRadius z) (m:ℕ) (hm:m=n∨m=n+1):
    let w:=((m:ℝ)+1)^(-q)
    ENNReal.ofReal (4400*((n+1:ℕ):ℝ)*Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))*
      ENNReal.ofReal (4*(w*|actualReferenceFiberDrift ρ v z|^α)^2)≤
      ENNReal.ofReal (70400*ballisticBulkLogConstant α (driftSpeed ρ v)):=by
  intro w
  let x:ℝ:=(n:ℝ)+1
  let y:ℝ:=(n:ℝ)+2
  let d:=|actualReferenceFiberDrift ρ v z|
  let ell:=Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z)
  let C:=ballisticBulkLogConstant α (driftSpeed ρ v)
  have hlog: d^(2*α)*ell≤C*y^2:=by
    have h:=actualBallisticBulkLogWeight n α ρ hα v z hr
    convert h using 1 <;> simp [C,y]
  have hC:0≤C:=by
    have hs:=driftSpeed_nonneg ρ v
    unfold C ballisticBulkLogConstant;positivity
  have hW:x*y^2*w^2≤4:=by
    rcases hm with hm|hm
    · subst m
      exact (actualBallisticBulkPolynomialAbsorption n q hq).1
    · subst m
      have h:= (actualBallisticBulkPolynomialAbsorption n q hq).2
      convert h using 1 <;> unfold w x y <;> push_cast <;> ring
  have he:(d^α)^2=d^(2*α):=by rw [←Real.rpow_natCast,←Real.rpow_mul (by unfold d;positivity)];congr 1;ring
  have hel:0≤Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z):=by
    apply Real.log_nonneg
    have hdiv:0≤((n+1:ℕ):ℝ)/physicalMomentumRadius z:=by positivity
    linarith
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change 4400*((n+1:ℕ):ℝ)*ell*(4*(w*d^α)^2)≤_
  rw [mul_pow,he,show ((n+1:ℕ):ℝ)=x by unfold x;push_cast;ring]
  calc
    _=17600*x*w^2*(d^(2*α)*ell):=by ring
    _≤17600*x*w^2*(C*y^2):=mul_le_mul_of_nonneg_left hlog (by unfold x;positivity)
    _=17600*C*(x*y^2*w^2):=by ring
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hW (show 0≤17600*C by positivity)]

set_option maxHeartbeats 1800000 in
theorem actualBallisticBulkBothFiberTest (n:ℕ) (hn:0<n) (lam t₀ t₁ q α ρ:ℝ)
    (hlam:0<lam) (ht₀:1≤t₀) (ht₁:1≤t₁) (hα:0<α) (hq:2≤q)
    (v:Fin 2→ℝ) (b:Site) (hb:b≠(0,0)) (hbN:neighbor (0,0) b) (u c:GlobalCloudL2):
    let w₀:=((n:ℝ)+1)^(-q)
    let w₁:=((n+1:ℕ)+1:ℝ)^(-q)
    let H₀:=actualBallisticTestCloud n hn lam t₀ w₀ α ρ hlam ht₀ hα.le v u
    let H₁:=actualBallisticTestCloud (n+1) (by omega) lam t₁ w₁ α ρ hlam ht₁ hα.le v c
    let U:=actualReferenceResolventInverse n lam (t₀/2) hlam (by positivity) u
    let V:=actualReferenceResolventInverse (n+1) lam (t₁/2) hlam (by positivity) c
    let d:=actualReferenceFiberDrift ρ v
    let Z₀:=fun z:UnitTorus2=>ENNReal.ofReal ((d z)^2*(w₀*|d z|^α)^2*actualReferenceFiberAuxEnergy n lam t₀ (actualReferenceFiberOfSpectrum n hn U (actualReferenceVecL2 U) z))
    let Z₁:=fun z:UnitTorus2=>ENNReal.ofReal ((d z)^2*(w₁*|d z|^α)^2*actualReferenceFiberAuxEnergy (n+1) lam t₁ (actualReferenceFiberOfSpectrum (n+1) (by omega) V (actualReferenceVecL2 V) z))
    let K:=ENNReal.ofReal (70400*ballisticBulkLogConstant α (driftSpeed ρ v))
    ∀ᵐ z:UnitTorus2 ∂volume,
      ENNReal.ofReal (‖actualBulkFiberPair n b (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)
         (actualReferenceFiberOfSpectrum (n+1) (by omega) H₁ (actualReferenceVecL2 H₁) z)‖^2)≤
        K*actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)*Z₁ z ∧
      ENNReal.ofReal (‖actualBulkFiberPair n b (actualReferenceFiberOfSpectrum n hn H₀ (actualReferenceVecL2 H₀) z)
         (actualReferenceFiberOfSpectrum (n+1) (by omega) c (actualReferenceVecL2 c) z)‖^2)≤
        K*actualFiberEnergy (n+1) (actualReferenceFiberOfSpectrum (n+1) (by omega) c (actualReferenceVecL2 c) z)*Z₀ z:=by
  intro w₀ w₁ H₀ H₁ U V d Z₀ Z₁ K
  filter_upwards [actualBulkReferenceFiberPairLog n hn u H₁ b hb hbN,actualBulkReferenceFiberPairLog n hn H₀ c b hb hbN,
    actualBallisticTestFiberEnergyPointBound n hn lam t₀ w₀ α ρ hlam ht₀ hα.le v u,
    actualBallisticTestFiberEnergyPointBound (n+1) (by omega) lam t₁ w₁ α ρ hlam ht₁ hα.le v c,actualReferencePrincipal_nonzero] with z hP₁ hP₀ hE₀ hE₁ hR
  have hr:0<physicalMomentumRadius z:=Real.sqrt_pos.2 hR
  let L:=ENNReal.ofReal (4400*((n+1:ℕ):ℝ)*Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))
  let E₀:=actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)
  let E₁:=actualFiberEnergy (n+1) (actualReferenceFiberOfSpectrum (n+1) (by omega) c (actualReferenceVecL2 c) z)
  let X₀:=actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn H₀ (actualReferenceVecL2 H₀) z)
  let X₁:=actualFiberEnergy (n+1) (actualReferenceFiberOfSpectrum (n+1) (by omega) H₁ (actualReferenceVecL2 H₁) z)
  have hC₀:L*ENNReal.ofReal (4*(w₀*|d z|^α)^2)≤K:=actualBallisticBulkCoefficientUniform n q α ρ hq hα v z hr n (Or.inl rfl)
  have hC₁:L*ENNReal.ofReal (4*(w₁*|d z|^α)^2)≤K:=actualBallisticBulkCoefficientUniform n q α ρ hq hα v z hr (n+1) (Or.inr rfl)
  change X₀≤ENNReal.ofReal (4*(w₀*|d z|^α)^2)*Z₀ z at hE₀
  change X₁≤ENNReal.ofReal (4*(w₁*|d z|^α)^2)*Z₁ z at hE₁
  constructor
  · apply hP₁.trans
    change L*X₁*E₀≤K*E₀*Z₁ z
    calc
      _≤L*(ENNReal.ofReal (4*(w₁*|d z|^α)^2)*Z₁ z)*E₀:=mul_le_mul_right' (mul_le_mul_left' hE₁ _) _
      _=(L*ENNReal.ofReal (4*(w₁*|d z|^α)^2))*E₀*Z₁ z:=by ac_rfl
      _≤_:=mul_le_mul_right' (mul_le_mul_right' hC₁ _) _
  · apply hP₀.trans
    change L*E₁*X₀≤K*E₁*Z₀ z
    calc
      _≤L*E₁*(ENNReal.ofReal (4*(w₀*|d z|^α)^2)*Z₀ z):=mul_le_mul_left' hE₀ _
      _=(L*ENNReal.ofReal (4*(w₀*|d z|^α)^2))*E₁*Z₀ z:=by ac_rfl
      _≤_:=mul_le_mul_right' (mul_le_mul_right' hC₀ _) _

#print axioms actualBallisticBulkCoefficientUniform
#print axioms actualBallisticBulkBothFiberTest
end
end ASEPTwoPin
