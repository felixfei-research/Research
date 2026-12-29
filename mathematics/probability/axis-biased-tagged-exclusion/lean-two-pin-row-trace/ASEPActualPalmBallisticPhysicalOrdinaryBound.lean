import ASEPActualPalmBallisticSameDegreeRemainderBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmBallisticOrdinaryAnchorBothRealBound (D:Finset ℕ) (lam T q α ρ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:1≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (j:Fin 2) (f:GlobalCloudL2×GlobalCloudL2) (hf:f∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
    let K:=98*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
    (∑k∈D,‖actualCylinderCoefficientInner (H (k+1)) (actualPalmAxisAnchorOrdinaryDifference (0,0) j (u (k+1)))‖)≤
      (2*Real.sqrt K.toReal)*Real.sqrt (E.toReal*Z.toReal)∧
    (∑k∈D,‖actualCylinderCoefficientInner (u (k+2)) (actualPalmAxisAnchorOrdinaryDifference (0,0) j (H k))‖)≤
      (2*Real.sqrt K.toReal)*Real.sqrt (E.toReal*Z.toReal):=by
  intro u x t w ht H Z E K
  have hE:E≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy f hf).1
  have hZ:Z≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v f hf (fun _=>8)).2
  have hK:K≠⊤:=by unfold K;finiteness
  let X:=Real.sqrt K.toReal*Real.sqrt (E.toReal*Z.toReal)
  have hX:0≤X:=by unfold X;positivity
  have Hpair (b:Site) (s:Fin 2→ℤ) (hb:b=(0,0)∨neighbor b (0,0)) (hs:∃j:Fin 2,s=Pi.single j 1∨s= -(Pi.single j 1)):
      (∑k∈D,‖actualOrdinaryPinDeltaPair b (0,0) s (u (k+1)) (H (k+1))‖)≤X∧
      (∑k∈D,‖actualOrdinaryPinDeltaPair b (0,0) s (H k) (u (k+2))‖)≤X:=by
    rcases hb with rfl|hb
    · simp only [actualOrdinaryPinDeltaPairSame,norm_zero,Finset.sum_const_zero]
      exact ⟨hX,hX⟩
    · have hh:=actualPalmBallisticOrdinaryBothGlobalTestBound D lam T q α ρ hlam hT hα hq hρ hρ1 p hp hpos hx hy v b (0,0) hb s hs f hf
      exact ⟨actualBallisticFiniteNormReal D _ K E Z hK hE hZ hh.1,actualBallisticFiniteNormReal D _ K E Z hK hE hZ hh.2⟩
  have h1:=Hpair _ (Pi.single j 1) (actualPalmOrdinaryAnchorNeighbor j).1 ⟨j,Or.inl rfl⟩
  have h2:=Hpair _ (-(Pi.single j 1)) (actualPalmOrdinaryAnchorNeighbor j).2 ⟨j,Or.inr rfl⟩
  simp_rw [actualPalmAxisOrdinaryRaisePairExact]
  constructor
  · exact (actualBallisticNormSumSub D _ _).trans ((add_le_add h1.1 h2.1).trans_eq (by unfold X;ring))
  · exact (actualBallisticNormSumSub D _ _).trans ((add_le_add h1.2 h2.2).trans_eq (by unfold X;ring))

#print axioms actualPalmBallisticOrdinaryAnchorBothRealBound
end
end ASEPTwoPin
