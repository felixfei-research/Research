import ASEPActualCommonPinWeightedPair
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2500000

theorem actualCommonPinDegreePairSum (D:Finset ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (a:Site)
    (u:ℕ→FiberPairLp) (child:ℕ→Finset Site→ℂ) (hc:∀n,Summable fun B=>‖child n B‖^2)
    (hE:∀n,complexExchangeEnergy (n+1) (child n)≠⊤)
    (hM:∀n:ℕ,n∈D→ENNReal.ofReal (((n:ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass n ρ v (u n)≠⊤):
    ENNReal.ofReal ((∑n∈D,((n:ℝ)+1)⁻¹^3*‖actualCommonPinDriftPair n ρ v a (u n) (child n) (hc n)‖)^2)≤
      (9216000:ℝ≥0∞)*(∑n∈D,ENNReal.ofReal (((n:ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass n ρ v (u n))*
      (∑n∈D,complexExchangeEnergy (n+1) (child n)):=by
  let M:=fun n:ℕ=>ENNReal.ofReal (((n:ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass n ρ v (u n)
  let E:=fun n=>complexExchangeEnergy (n+1) (child n)
  let P:=fun n:ℕ=>((n:ℝ)+1)⁻¹^3*‖actualCommonPinDriftPair n ρ v a (u n) (child n) (hc n)‖
  let K:ℝ:=9216000
  have hP:∀n,0≤P n:=by intro n;unfold P;positivity
  have hpair (n:ℕ) (hn:n∈D):P n≤Real.sqrt (K*(M n).toReal)*Real.sqrt (E n).toReal:=by
    have h:=actualCommonPinWeightedSquare n ρ v a (u n) (child n) (hc n) (hE n)
    change ENNReal.ofReal ((P n)^2)≤(9216000:ℝ≥0∞)*(M n)*E n at h
    -- retain association of actual native estimate
    have hr:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) (hM n hn)) (hE n)) h
    rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hr
    apply (sq_le_sq₀ (hP n) (by positivity)).1
    calc
      P n^2≤K*(M n).toReal*(E n).toReal:=hr
      _=_:=by rw [mul_pow,Real.sq_sqrt (show 0≤K*(M n).toReal by unfold K;positivity),Real.sq_sqrt ENNReal.toReal_nonneg]
  have hsum:∑n∈D,P n≤∑n∈D,Real.sqrt (K*(M n).toReal)*Real.sqrt (E n).toReal:=
    Finset.sum_le_sum fun n hn=>hpair n hn
  have hs0:0≤∑n∈D,P n:=Finset.sum_nonneg fun n _=>hP n
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq D (fun n=>Real.sqrt (K*(M n).toReal)) (fun n=>Real.sqrt (E n).toReal)
  have hsq: (∑n∈D,P n)^2≤K*(∑n∈D,(M n).toReal)*(∑n∈D,(E n).toReal):=by
    apply ((sq_le_sq₀ hs0 (hs0.trans hsum)).2 hsum).trans
    simp_rw [Real.sq_sqrt (by unfold K;positivity :0≤K*(M _).toReal),Real.sq_sqrt ENNReal.toReal_nonneg] at hcs
    rw [←Finset.mul_sum] at hcs
    exact hcs
  apply (ENNReal.ofReal_le_ofReal hsq).trans
  rw [ENNReal.ofReal_mul (by unfold K;positivity),ENNReal.ofReal_mul (by unfold K;positivity)]
  -- simplify finite sums of finite nonnegative extended energies
  have hms:ENNReal.ofReal (∑n∈D,(M n).toReal)=∑n∈D,M n:=by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _=>ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun n hn=>ENNReal.ofReal_toReal (hM n hn)
  have hes:ENNReal.ofReal (∑n∈D,(E n).toReal)=∑n∈D,E n:=by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _=>ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun n _=>ENNReal.ofReal_toReal (hE n)
  rw [hms,hes]
  change ENNReal.ofReal K*(∑n∈D,M n)*(∑n∈D,E n)≤9216000*(∑n∈D,M n)*(∑n∈D,E n)
  have hK:ENNReal.ofReal K=9216000:=by unfold K;norm_num
  rw [hK]

#print axioms actualCommonPinDegreePairSum
end
end ASEPTwoPin
