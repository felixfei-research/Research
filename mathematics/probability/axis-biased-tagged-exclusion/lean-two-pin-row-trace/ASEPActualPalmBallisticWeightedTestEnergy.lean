import ASEPActualPalmBallisticFullGraphZ
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem ballisticPolynomialWeightAbsorption (x q:ℝ) (r:ℕ) (hx:1≤x) (hq:(r:ℝ)/2≤q):
    x^r*(x^(-q))^2≤1:=by
  have hx0:0<x:=by linarith
  rw [←Real.rpow_natCast,←Real.rpow_natCast (x^(-q)) 2,←Real.rpow_mul hx0.le,←Real.rpow_add hx0]
  exact Real.rpow_le_one_of_one_le_of_nonpos hx (by push_cast;linarith)

theorem actualBallisticWeightedTestEnergyBound (n:ℕ) (hn:0<n) (lam t q α ρ:ℝ) (r:ℕ) (hlam:0<lam) (ht:1≤t)
    (hα:0≤α) (hq:(r:ℝ)/2≤q) (v:Fin 2→ℝ) (u:GlobalCloudL2):
    let x:ℝ:=(n:ℝ)+1
    let w:=x^(-q)
    let H:=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u
    let Z:=actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v u
    ENNReal.ofReal (x^r)*complexExchangeEnergy n H≤
      ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)*Z:=by
  intro x w H Z
  let s:=actualBallisticDriftBound ρ v
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have hs:0<s:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hZ:=actualBallisticDegreeZFullExact n hn lam t w α ρ hlam ht hα v u
  have hG:=actualBallisticTestCloudGraphEnergyBound n hn lam t w α ρ hlam ht hα v u
  change _≤ENNReal.ofReal ((w*s^α)^2)*_ at hG
  rw [←hZ] at hG
  have hE:ENNReal.ofReal (t/4)*complexExchangeEnergy n H≤ENNReal.ofReal ((w*s^α)^2)*Z:=
    (le_add_left le_rfl).trans hG
  have h4:complexExchangeEnergy n H≤ENNReal.ofReal (4*(w*s^α)^2)*Z:=by
    have h1:ENNReal.ofReal (1/4:ℝ)*complexExchangeEnergy n H≤ENNReal.ofReal ((w*s^α)^2)*Z:=
      (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by linarith:1/4≤t/4)) _).trans hE
    have he:ENNReal.ofReal (4:ℝ)*ENNReal.ofReal (1/4:ℝ)=1:=by rw [←ENNReal.ofReal_mul (by norm_num)];norm_num
    have hh:=mul_le_mul_left' h1 (ENNReal.ofReal (4:ℝ))
    rw [←mul_assoc,he,one_mul,←mul_assoc,←ENNReal.ofReal_mul (by norm_num)] at hh
    exact hh
  apply (mul_le_mul_left' h4 _).trans
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  have hb:x^r*w^2≤1:=ballisticPolynomialWeightAbsorption x q r hx hq
  have h: x^r*(4*(w*s^α)^2)=4*(s^α)^2*(x^r*w^2):=by ring
  rw [h]
  exact mul_le_of_le_one_right (by positivity) hb

#print axioms ballisticPolynomialWeightAbsorption
#print axioms actualBallisticWeightedTestEnergyBound
end
end ASEPTwoPin
