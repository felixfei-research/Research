import ASEPActualPalmBallisticPhysicalConveyorCutBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2500000

theorem actualPalmBulkWeightedPairForwardExact (p:Fin 4→ℝ) (n:ℕ) (u g:GlobalCloudL2):
    actualBulkWeightedPair actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) n u g=
      (actualPalmTaggedVelocity p 0:ℂ)*actualBulkPhysicalPairing n (1,0) u g+
      (actualPalmTaggedVelocity p 1:ℂ)*actualBulkPhysicalPairing n (0,1) u g:=by
  unfold actualBulkWeightedPair actualPalmBulkForwardSites actualPalmBulkForwardWeight
  rw [Finset.sum_insert (by simp),Finset.sum_singleton]
  simp

theorem actualPalmBallisticBulkWeightedBothRealBound (D:Finset ℕ) (lam T q α ρ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:2≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (f:GlobalCloudL2×GlobalCloudL2) (hf:f∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
    let K:=ENNReal.ofReal (70400*ballisticBulkLogConstant α (driftSpeed ρ v))
    let C:=(‖(actualPalmTaggedVelocity p 0:ℂ)‖+‖(actualPalmTaggedVelocity p 1:ℂ)‖)*Real.sqrt K.toReal
    (∑k∈D,‖actualBulkWeightedPair actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) (k+1) (u (k+1)) (H (k+1))‖)≤C*Real.sqrt (E.toReal*Z.toReal)∧
    (∑k∈D,‖actualBulkWeightedPair actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) (k+1) (H k) (u (k+2))‖)≤C*Real.sqrt (E.toReal*Z.toReal):=by
  intro u x t w ht H Z E K C
  have hE:E≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy f hf).1
  have hZ:Z≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v f hf (fun _=>8)).2
  have hK:K≠⊤:=by unfold K;finiteness
  have h1:=actualPalmBallisticBulkBothGlobalTestBound D lam T q α ρ hlam hT hα hq hρ hρ1 p hp hpos hx hy v (1,0) (by norm_num) (by norm_num [neighbor]) f hf
  have h2:=actualPalmBallisticBulkBothGlobalTestBound D lam T q α ρ hlam hT hα hq hρ hρ1 p hp hpos hx hy v (0,1) (by norm_num) (by norm_num [neighbor]) f hf
  have hA:=actualBallisticFiniteNormReal D _ K E Z hK hE hZ h1.1
  have hB:=actualBallisticFiniteNormReal D _ K E Z hK hE hZ h2.1
  have hC:=actualBallisticFiniteNormReal D _ K E Z hK hE hZ h1.2
  have hD:=actualBallisticFiniteNormReal D _ K E Z hK hE hZ h2.2
  simp_rw [actualPalmBulkWeightedPairForwardExact]
  constructor
  · apply le_trans (actualBallisticNormSumAdd D _ _)
    rw [actualBallisticNormSumMul,actualBallisticNormSumMul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _)) (mul_le_mul_of_nonneg_left hB (norm_nonneg _))).trans_eq (by unfold C;ring)
  · apply le_trans (actualBallisticNormSumAdd D _ _)
    rw [actualBallisticNormSumMul,actualBallisticNormSumMul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hC (norm_nonneg _)) (mul_le_mul_of_nonneg_left hD (norm_nonneg _))).trans_eq (by unfold C;ring)

#print axioms actualPalmBulkWeightedPairForwardExact
#print axioms actualPalmBallisticBulkWeightedBothRealBound
end
end ASEPTwoPin
