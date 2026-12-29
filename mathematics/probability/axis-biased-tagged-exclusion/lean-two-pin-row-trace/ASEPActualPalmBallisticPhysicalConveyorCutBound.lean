import ASEPActualPalmBallisticPhysicalOrdinaryBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2500000

theorem actualPalmBallisticPhysicalConveyorBothRealBound (D:Finset ℕ) (lam T q α ρ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:1≤q)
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
    let K:=8*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
    (∑k∈D,‖actualCylinderCoefficientInner (H (k+1)) (actualPalmVerticalConveyorRaise (u (k+1)))‖)≤
      (2*Real.sqrt K.toReal)*Real.sqrt (E.toReal*Z.toReal)∧
    (∑k∈D,‖actualCylinderCoefficientInner (u (k+2)) (actualPalmVerticalConveyorRaise (H k))‖)≤
      (2*Real.sqrt K.toReal)*Real.sqrt (E.toReal*Z.toReal):=by
  intro u x t w ht H Z E K
  have hE:E≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy f hf).1
  have hZ:Z≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v f hf (fun _=>8)).2
  have hK:K≠⊤:=by unfold K;finiteness
  have h1:=(actualPalmBallisticCutConveyorGlobalTest D lam T q α ρ hlam hT hα hq hρ hρ1 p hp hpos hx hy v .verticalForward (Or.inr rfl) false (squeezeSite (0,1)) f hf).2
  have h2:=(actualPalmBallisticCutConveyorGlobalTest D lam T q α ρ hlam hT hα hq hρ hρ1 p hp hpos hx hy v .verticalForward (Or.inr rfl) true (squeezeSite (0,-1)) f hf).2
  have hA:=actualBallisticFiniteNormReal D _ K E Z hK hE hZ h1.1
  have hB:=actualBallisticFiniteNormReal D _ K E Z hK hE hZ h2.1
  have hC:=actualBallisticFiniteNormReal D _ K E Z hK hE hZ h1.2
  have hD:=actualBallisticFiniteNormReal D _ K E Z hK hE hZ h2.2
  simp_rw [actualPalmVerticalConveyorRaisePairExact]
  exact ⟨(actualBallisticNormSumSub D _ _).trans ((add_le_add hA hB).trans_eq (by ring)),
    (actualBallisticNormSumSub D _ _).trans ((add_le_add hC hD).trans_eq (by ring))⟩

theorem actualPalmBallisticPhysicalCutBothRealBound (D:Finset ℕ) (lam T q α ρ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:1≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward) (f:GlobalCloudL2×GlobalCloudL2) (hf:f∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
    let K:=108*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
    let c:ℂ:=Real.sqrt (ρ*(1-ρ))
    (∑k∈D,‖actualCylinderCoefficientInner (H (k+1)) (actualPalmCutRaisingPhysicalCoeff ρ j (u (k+1)))‖)≤
      (‖-2*c‖*Real.sqrt K.toReal)*Real.sqrt (E.toReal*Z.toReal)∧
    (∑k∈D,‖actualCylinderCoefficientInner (u (k+2)) (actualPalmCutRaisingPhysicalCoeff ρ j (H k))‖)≤
      (‖-2*c‖*Real.sqrt K.toReal)*Real.sqrt (E.toReal*Z.toReal):=by
  intro u x t w ht H Z E K c
  have hE:E≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy f hf).1
  have hZ:Z≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v f hf (fun _=>8)).2
  have hK:K≠⊤:=by unfold K;finiteness
  have h:=(actualPalmBallisticCutConveyorGlobalTest D lam T q α ρ hlam hT hα hq hρ hρ1 p hp hpos hx hy v j hj false (0,0) f hf).1
  have hA:=actualBallisticFiniteNormReal D _ K E Z hK hE hZ h.1
  have hB:=actualBallisticFiniteNormReal D _ K E Z hK hE hZ h.2
  simp_rw [actualPalmCutRaisingPhysicalForm]
  constructor
  · change (∑k∈D,‖(-2*c)*actualPalmCutRaiseForm j (u (k+1)) (H (k+1))‖)≤_
    rw [actualBallisticNormSumMul]
    exact (mul_le_mul_of_nonneg_left hA (norm_nonneg (-2*c))).trans_eq (by ring)
  · change (∑k∈D,‖(-2*c)*actualPalmCutRaiseForm j (H k) (u (k+2))‖)≤_
    rw [actualBallisticNormSumMul]
    exact (mul_le_mul_of_nonneg_left hB (norm_nonneg (-2*c))).trans_eq (by ring)

#print axioms actualPalmBallisticPhysicalConveyorBothRealBound
#print axioms actualPalmBallisticPhysicalCutBothRealBound
end
end ASEPTwoPin
