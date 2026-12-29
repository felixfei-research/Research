import ASEPActualPalmBallisticOrdinaryTestPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

set_option maxHeartbeats 2000000 in
theorem actualPalmBallisticOrdinaryBothGlobalTestBound (D:Finset ℕ) (lam T q α ρ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:1≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (b c:Site) (hbc:neighbor b c) (shift:Fin 2→ℤ) (hshift:∃j:Fin 2,shift=Pi.single j 1∨shift= -(Pi.single j 1))
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let u:=fun n=>actualCloudDegreeLpRestriction a.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
    let K:=98*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
    ENNReal.ofReal ((∑k∈D,‖actualOrdinaryPinDeltaPair b c shift (u (k+1)) (H (k+1))‖)^2)≤K*E*(∑'k:ℕ,Z k)∧
      ENNReal.ofReal ((∑k∈D,‖actualOrdinaryPinDeltaPair b c shift (H k) (u (k+2))‖)^2)≤K*E*(∑'k:ℕ,Z k):=by
  intro u x t w ht H Z E K
  have hE:E≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).1
  have hZ:(∑'k:ℕ,Z k)≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v a ha (fun _=>8)).2
  have hK:K≠⊤:=by unfold K;finiteness
  let E₀:=fun k:ℕ=>complexExchangeEnergy (k+1) (u (k+1))
  let E₁:=fun k:ℕ=>complexExchangeEnergy (k+2) (u (k+2))
  let Z₁:=fun k:ℕ=>Z (k+1)
  have hE₀:(∑'k:ℕ,E₀ k)≤E:=ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _
  have hE₁:(∑'k:ℕ,E₁ k)≤E:=ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h=>Nat.add_right_cancel h:Function.Injective (fun k:ℕ=>k+2)) _
  have hZ₁:(∑'k:ℕ,Z₁ k)≤∑'k:ℕ,Z k:=ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _
  have hpair (k:ℕ):ENNReal.ofReal (‖actualOrdinaryPinDeltaPair b c shift (u (k+1)) (H (k+1))‖^2)≤K*E₀ k*Z₁ k ∧
      ENNReal.ofReal (‖actualOrdinaryPinDeltaPair b c shift (H k) (u (k+2))‖^2)≤K*E₁ k*Z k:=
    actualBallisticOrdinaryBothTestPairBound (k+1) (by omega) lam (t (k+1)) (t (k+2)) q α ρ hlam (ht (k+1)) (ht (k+2)) hα.le hq v b c hbc shift hshift
      (u (k+1)) (u (k+2)) (actualCloudDegreeLpHomogeneous a.1 (k+1)) (actualCloudDegreeLpHomogeneous a.1 (k+2))
  constructor
  · have hCS:=ballisticFinitePairCauchy D K hK E₀ Z₁ (fun k=>‖actualOrdinaryPinDeltaPair b c shift (u (k+1)) (H (k+1))‖)
      (fun k _=>ne_top_of_le_ne_top hE ((ENNReal.le_tsum k).trans hE₀)) (fun k _=>ne_top_of_le_ne_top hZ ((ENNReal.le_tsum k).trans hZ₁))
      (fun _ _=>norm_nonneg _) (fun k _=>(hpair k).1)
    exact hCS.trans (mul_le_mul' (mul_le_mul_left' ((ENNReal.sum_le_tsum D).trans hE₀) _) ((ENNReal.sum_le_tsum D).trans hZ₁))
  · have hCS:=ballisticFinitePairCauchy D K hK E₁ Z (fun k=>‖actualOrdinaryPinDeltaPair b c shift (H k) (u (k+2))‖)
      (fun k _=>ne_top_of_le_ne_top hE ((ENNReal.le_tsum k).trans hE₁)) (fun k _=>ne_top_of_le_ne_top hZ (ENNReal.le_tsum k))
      (fun _ _=>norm_nonneg _) (fun k _=>(hpair k).2)
    exact hCS.trans (mul_le_mul' (mul_le_mul_left' ((ENNReal.sum_le_tsum D).trans hE₁) _) (ENNReal.sum_le_tsum D))

#print axioms actualPalmBallisticOrdinaryBothGlobalTestBound
end
end ASEPTwoPin
