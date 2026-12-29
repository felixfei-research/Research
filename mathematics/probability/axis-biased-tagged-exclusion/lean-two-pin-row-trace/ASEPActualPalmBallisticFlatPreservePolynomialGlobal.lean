import ASEPActualPalmBallisticFlatPreserveGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPalmBallisticFlatPreserveGlobalBound (D:Finset ℕ) (lam T q α ρ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:1≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (e:Site≃Site) (z:Site) (he:(e=tyEquiv∧z=(0,1))∨(e=horizontalShiftEquiv 1∧z=(1,0)))
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let u:=fun n=>actualCloudDegreeLpRestriction a.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
    let K:=ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
    ENNReal.ofReal ((∑k∈D,‖actualFlatBulkPreserveDiscrepancy ρ (k+1) z e (u (k+1)) (H k)‖)^2)≤
      (4*ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2))*K*E*(∑'k:ℕ,Z k):=by
  intro u x t w ht H Z E K
  apply actualPalmBallisticPreservingPolynomialGlobalBound D lam T q α ρ 2 _ (by finiteness) hlam hT hα (by norm_num;linarith) (by linarith)
    hρ hρ1 p hp hpos hx hy v (fun k=>actualFlatBulkPreserveDiscrepancy ρ (k+1) z e) _ a ha
  intro k u c hu hc
  apply (actualFlatBulkPreserveDiscrepancyL2 ρ hρ.le hρ1.le (k+1) z e he u c hu hc).trans
  have h:((k+1:ℕ):ℝ≥0∞)≤((k+2:ℕ):ℝ≥0∞):=by exact_mod_cast Nat.le_succ (k+1)
  calc
    _=4*ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*((k+1:ℕ):ℝ≥0∞)^2*complexExchangeEnergy (k+1) u*complexExchangeEnergy (k+1) c:=by push_cast;ring
    _≤_:=mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' (pow_le_pow_left' h 2) _) _) _

#print axioms actualPalmBallisticFlatPreserveGlobalBound
end
end ASEPTwoPin
