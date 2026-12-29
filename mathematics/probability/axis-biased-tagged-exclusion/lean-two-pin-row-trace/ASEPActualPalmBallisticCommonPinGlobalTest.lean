import ASEPActualPalmBallisticFinitePairCauchy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

set_option maxHeartbeats 2500000 in
theorem actualPalmBallisticCommonPinGlobalTestBound (D:Finset ℕ) (lam T q α ρ c γ eps:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hα1:α<1) (hq:3≤q) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (heps:0<eps)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (anchor:Site) (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let u:=fun n=>actualCloudDegreeLpRestriction a.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let δ:=ballisticDegreeRadius c γ
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let A:=∑'k:ℕ,actualDegreeBallisticA (k+1) (by omega) lam (δ (k+1)) (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let C:=∑'n:ℕ,ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
    let E:=∑'k:ℕ,complexExchangeEnergy (k+1) (u (k+1))
    ENNReal.ofReal ((∑k∈D,‖actualCommonPinDriftPair (k+1) ρ v anchor (u (k+1)) (H (k+1)) (actualReferenceVecL2 (H (k+1)))‖)^2)≤
      (9216000:ℝ≥0∞)*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)*
        (ENNReal.ofReal eps*(∑'k:ℕ,Z k)+ENNReal.ofReal (C.toReal^2/(4*eps))*A+
         ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)*E)*(∑'k:ℕ,Z k):=by
  intro u x t w δ ht H A Z C E
  let K:ℝ≥0∞:=9216000*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
  let M:=fun k:ℕ=>ENNReal.ofReal ((x (k+1))⁻¹^3)*actualDegreeDriftLogMass (k+1) ρ v (u (k+1))
  let P:=fun k:ℕ=>‖actualCommonPinDriftPair (k+1) ρ v anchor (u (k+1)) (H (k+1)) (actualReferenceVecL2 (H (k+1)))‖
  let Zlow:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ (δ (k+1)) hlam (ht (k+1)) v (u (k+1))
  let G:=ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)
  have hA:A≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v a ha δ).1
  have hZ:(∑'k:ℕ,Z k)≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v a ha (fun _=>8)).2
  have hE:E≠⊤:=ne_top_of_le_ne_top ((actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).1)
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _)
  have hZlow:(∑'k:ℕ,Zlow k)≤∑'k:ℕ,Z k:=by
    apply ENNReal.tsum_le_tsum;intro k
    exact (actualBallisticDegreeZLeFull (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ (δ (k+1)) hlam (ht (k+1)) hα.le v (u (k+1))).trans_eq
      (actualBallisticDegreeZFullExact (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))).symm
  have hM:=actualAllDegreeBallisticWeighted lam T q α ρ c γ hlam hT hα hα1 hc hγ hγ1 v u
  change C≠⊤ ∧ (∑'k:ℕ,M k)≤C*A^(1/2:ℝ)*(∑'k:ℕ,Zlow k)^(1/2:ℝ)+G*E at hM
  have hMY:(∑'k:ℕ,M k)≤ENNReal.ofReal eps*(∑'k:ℕ,Z k)+ENNReal.ofReal (C.toReal^2/(4*eps))*A+G*E:=by
    apply hM.2.trans
    apply (add_le_add_right (mul_le_mul_left' (ENNReal.rpow_le_rpow hZlow (by norm_num:0≤(1/2:ℝ))) _) _).trans
    exact add_le_add_right (ballisticENNRealYoung C A (∑'k:ℕ,Z k) hM.1 hA hZ eps heps) _
  have hMf:(∑'k:ℕ,M k)≠⊤:=ne_top_of_le_ne_top (by finiteness) hMY
  have hP:∀k∈D,ENNReal.ofReal ((P k)^2)≤K*M k*Z (k+1):=by
    intro k hk
    exact actualBallisticCommonPinTestPairBound (k+1) (by omega) lam (t (k+2)) q α ρ hlam (ht (k+2)) hα.le hq v anchor (u (k+1)) (u (k+2))
  have hCS:=ballisticFinitePairCauchy D K (by unfold K;finiteness) M (fun k=>Z (k+1)) P
      (fun k _=>ne_top_of_le_ne_top hMf (ENNReal.le_tsum k)) (fun k _=>ne_top_of_le_ne_top hZ (ENNReal.le_tsum (k+1))) (fun _ _=>norm_nonneg _) hP
  have hS:(∑k∈D,Z (k+1))≤∑'k:ℕ,Z k:=(ENNReal.sum_le_tsum D).trans
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective Z)
  exact hCS.trans (mul_le_mul' (mul_le_mul_left' ((ENNReal.sum_le_tsum D).trans hMY) K) hS)

#print axioms actualPalmBallisticCommonPinGlobalTestBound
end
end ASEPTwoPin
