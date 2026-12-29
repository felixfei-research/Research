import ASEPActualPalmBallisticAdjacentPolynomialGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBallisticCutPolynomialPair (k:ℕ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (u c:GlobalCloudL2) (hc:∀B,B.card≠k+2→c B=0):
    ENNReal.ofReal (‖actualPalmCutRaiseForm j u c‖^2)≤108*((k+2:ℕ):ℝ≥0∞)^2*complexExchangeEnergy (k+1) u*complexExchangeEnergy (k+2) c:=by
  apply (actualPalmCutRaisingBound k j hj u c hc (actualPalmReferenceEnergyFinite _ _) (actualPalmReferenceEnergyFinite _ _)).trans
  unfold actualPalmCutTraceWeight
  have hk:((k+1:ℕ):ℝ≥0∞)≤((k+2:ℕ):ℝ≥0∞):=by exact_mod_cast Nat.le_succ (k+1)
  have h1:(1:ℝ≥0∞)≤((k+2:ℕ):ℝ≥0∞):=by exact_mod_cast (show 1≤k+2 by omega)
  have hpoly:((k+1:ℕ):ℝ≥0∞)≤((k+2:ℕ):ℝ≥0∞)^2:=hk.trans (by rw [pow_two];simpa using mul_le_mul_left' h1 ((k+2:ℕ):ℝ≥0∞))
  calc
    _=108*((k+1:ℕ):ℝ≥0∞)*complexExchangeEnergy (k+1) u*complexExchangeEnergy (k+2) c:=by ring
    _≤_:=mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' hpoly _) _) _

theorem actualBallisticConveyorPolynomialPair (k:ℕ) (rev:Bool) (b:Site) (u c:GlobalCloudL2)
    (hu:∀B,B.card≠k+1→u B=0) (hc:∀B,B.card≠k+2→c B=0):
    ENNReal.ofReal (‖actualPalmConveyorRaisePair rev b u c‖^2)≤8*((k+2:ℕ):ℝ≥0∞)^2*complexExchangeEnergy (k+1) u*complexExchangeEnergy (k+2) c:=by
  apply (actualPalmConveyorRaiseHigh rev k b u c hu hc).trans
  unfold actualPalmConveyorRaiseHighWeight
  have hk:((k+1:ℕ):ℝ≥0∞)≤((k+2:ℕ):ℝ≥0∞):=by exact_mod_cast Nat.le_succ (k+1)
  exact mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' (pow_le_pow_left' hk 2) _) _) _

theorem actualPalmBallisticCutConveyorGlobalTest (D:Finset ℕ) (lam T q α ρ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:1≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward) (rev:Bool) (b:Site)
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
    (ENNReal.ofReal ((∑k∈D,‖actualPalmCutRaiseForm j (u (k+1)) (H (k+1))‖)^2)≤108*K*E*(∑'k:ℕ,Z k)∧
      ENNReal.ofReal ((∑k∈D,‖actualPalmCutRaiseForm j (H k) (u (k+2))‖)^2)≤108*K*E*(∑'k:ℕ,Z k))∧
    (ENNReal.ofReal ((∑k∈D,‖actualPalmConveyorRaisePair rev b (u (k+1)) (H (k+1))‖)^2)≤8*K*E*(∑'k:ℕ,Z k)∧
      ENNReal.ofReal ((∑k∈D,‖actualPalmConveyorRaisePair rev b (H k) (u (k+2))‖)^2)≤8*K*E*(∑'k:ℕ,Z k)):=by
  intro u x t w ht H Z E K
  constructor
  · exact actualPalmBallisticPolynomialAdjacentGlobalTestBound D lam T q α ρ 2 108 (by norm_num) hlam hT hα (by norm_num;exact hq) (by linarith)
      hρ hρ1 p hp hpos hx hy v (fun _=>actualPalmCutRaiseForm j) (fun k u c _ hc=>actualBallisticCutPolynomialPair k j hj u c hc) a ha
  · exact actualPalmBallisticPolynomialAdjacentGlobalTestBound D lam T q α ρ 2 8 (by norm_num) hlam hT hα (by norm_num;exact hq) (by linarith)
      hρ hρ1 p hp hpos hx hy v (fun _=>actualPalmConveyorRaisePair rev b) (fun k u c hu hc=>actualBallisticConveyorPolynomialPair k rev b u c hu hc) a ha

#print axioms actualBallisticCutPolynomialPair
#print axioms actualBallisticConveyorPolynomialPair
#print axioms actualPalmBallisticCutConveyorGlobalTest
end
end ASEPTwoPin
