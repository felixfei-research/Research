import ASEPActualPalmBallisticPhysicalCommonRealBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def actualBallisticAdjacentRegularConstant (ρ α:ℝ) (p:Fin 4→ℝ):ℝ:=
  let v:=actualPalmTaggedVelocity p
  let d:ℂ:=Real.sqrt (ρ*(1-ρ))
  let K:=ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
  let B:=ENNReal.ofReal (70400*ballisticBulkLogConstant α (driftSpeed ρ v))
  let O:=2*Real.sqrt (98*K).toReal
  let V:=2*Real.sqrt (8*K).toReal
  let R:=‖-2*d‖*Real.sqrt (108*K).toReal
  ‖d‖*((‖(v 0:ℂ)‖+‖(v 1:ℂ)‖)*Real.sqrt B.toReal)+
    ‖-d/2*(v 0:ℂ)‖*O+‖-d/2*(v 1:ℂ)‖*O+‖-d/2*(v 1:ℂ)‖*V+
    ‖(1/2:ℂ)*(v 0:ℂ)‖*R+‖(1/2:ℂ)*(v 1:ℂ)‖*R

theorem actualBallisticAdjacentLinearCombination (D:Finset ℕ) (ρ:ℝ) (p:Fin 4→ℝ)
    (u g:ℕ→GlobalCloudL2) (X B O V R Y:ℝ)
    (hB:∑k∈D,‖actualBulkWeightedPair actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) (k+1) (u k) (g k)‖≤B*X)
    (hO:∀j:Fin 2,∑k∈D,‖actualCylinderCoefficientInner (g k) (actualPalmAxisAnchorOrdinaryDifference (0,0) j (u k))‖≤O*X)
    (hV:∑k∈D,‖actualCylinderCoefficientInner (g k) (actualPalmVerticalConveyorRaise (u k))‖≤V*X)
    (hR:∀j:TaggedShiftKind,j=.horizontalForward∨j=.verticalForward→
      ∑k∈D,‖actualCylinderCoefficientInner (g k) (actualPalmCutRaisingPhysicalCoeff ρ j (u k))‖≤R*X)
    (hY:∑k∈D,‖actualPalmMergedPinPair ρ (actualPalmTaggedVelocity p) (0,0) (u k) (g k)‖≤Y):
    let d:ℂ:=Real.sqrt (ρ*(1-ρ))
    let v:=actualPalmTaggedVelocity p
    (∑k∈D,‖actualPalmAdjacentNonStripForm ρ p (0,0) (k+1) (u k) (g k)‖)≤
      (‖d‖*B+‖-d/2*(v 0:ℂ)‖*O+‖-d/2*(v 1:ℂ)‖*O+‖-d/2*(v 1:ℂ)‖*V+
        ‖(1/2:ℂ)*(v 0:ℂ)‖*R+‖(1/2:ℂ)*(v 1:ℂ)‖*R)*X+‖d/(ρ:ℂ)‖*Y:=by
  intro d v
  let T:=fun k=> -d/2*(v 0:ℂ)*actualCylinderCoefficientInner (g k) (actualPalmAxisAnchorOrdinaryDifference (0,0) 0 (u k))+
    -d/2*(v 1:ℂ)*actualCylinderCoefficientInner (g k) (actualPalmAxisAnchorOrdinaryDifference (0,0) 1 (u k))+
    -d/2*(v 1:ℂ)*actualCylinderCoefficientInner (g k) (actualPalmVerticalConveyorRaise (u k))+
    (1/2:ℂ)*(v 0:ℂ)*actualCylinderCoefficientInner (g k) (actualPalmCutRaisingPhysicalCoeff ρ .horizontalForward (u k))+
    (1/2:ℂ)*(v 1:ℂ)*actualCylinderCoefficientInner (g k) (actualPalmCutRaisingPhysicalCoeff ρ .verticalForward (u k))
  let S:=fun k=>d*actualBulkWeightedPair actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) (k+1) (u k) (g k)
  let P:=fun k=>(d/(ρ:ℂ))*actualPalmMergedPinPair ρ v (0,0) (u k) (g k)
  have hT:=actualBallisticNormSumLinearFive D _ _ _ _ _ (-d/2*(v 0:ℂ)) (-d/2*(v 1:ℂ)) (-d/2*(v 1:ℂ))
    ((1/2:ℂ)*(v 0:ℂ)) ((1/2:ℂ)*(v 1:ℂ)) X O O V R R (hO 0) (hO 1) hV (hR _ (Or.inl rfl)) (hR _ (Or.inr rfl))
  change (∑k∈D,‖T k‖)≤_ at hT
  have hS:(∑k∈D,‖S k‖)≤‖d‖*(B*X):=by unfold S;rw [actualBallisticNormSumMul];exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  have hP:(∑k∈D,‖P k‖)≤‖d/(ρ:ℂ)‖*Y:=by unfold P;rw [actualBallisticNormSumMul];exact mul_le_mul_of_nonneg_left hY (norm_nonneg _)
  have he:∀k,actualPalmAdjacentNonStripForm ρ p (0,0) (k+1) (u k) (g k)=S k+T k-P k:=by
    intro k
    unfold actualPalmAdjacentNonStripForm S T P d v
    ring
  simp_rw [he]
  apply (actualBallisticNormSumSub D (fun k=>S k+T k) P).trans
  apply (add_le_add_right (actualBallisticNormSumAdd D S T) _).trans
  exact (add_le_add (add_le_add hS hT) hP).trans_eq (by ring)

theorem actualPalmBallisticAdjacentBothRemainderBound (D:Finset ℕ) (lam T q α ρ c γ eps:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hα1:α<1) (hq:3≤q) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (heps:0<eps)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (f:GlobalCloudL2×GlobalCloudL2) (hf:f∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let v:=actualPalmTaggedVelocity p
    let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
    let A:=∑'k:ℕ,actualDegreeBallisticA (k+1) (by omega) lam (ballisticDegreeRadius c γ (k+1)) (u (k+1))
    let C:=∑'n:ℕ,ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
    let G:=(Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2
    let K:=9216000*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
    let J:=ENNReal.ofReal (adjointGlobalDegreeConstant α (|ρ| *(∑j:Fin 2,|v j|)))
    let d:ℂ:=Real.sqrt (ρ*(1-ρ))
    let R:=actualBallisticAdjacentRegularConstant ρ α p
    (∑k∈D,‖actualPalmAdjacentNonStripForm ρ p (0,0) (k+1) (u (k+1)) (H (k+1))‖)+
    (∑k∈D,‖actualPalmAdjacentNonStripForm ρ p (0,0) (k+1) (H k) (u (k+2))‖)≤
      (2*R+‖d/(ρ:ℂ)‖*Real.sqrt J.toReal)*Real.sqrt (E.toReal*Z.toReal)+
      ‖d/(ρ:ℂ)‖*Real.sqrt K.toReal*Real.sqrt ((eps*Z.toReal+C.toReal^2/(4*eps)*A.toReal+G*E.toReal)*Z.toReal):=by
  intro v u x t w ht H Z E A C G K J d R
  have hB:=actualPalmBallisticBulkWeightedBothRealBound D lam T q α ρ hlam hT hα (by linarith) hρ hρ1 p hp hpos hx hy v f hf
  have hO(j:Fin 2):=actualPalmBallisticOrdinaryAnchorBothRealBound D lam T q α ρ hlam hT hα (by linarith) hρ hρ1 p hp hpos hx hy v j f hf
  have hV:=actualPalmBallisticPhysicalConveyorBothRealBound D lam T q α ρ hlam hT hα (by linarith) hρ hρ1 p hp hpos hx hy v f hf
  have hR(j:TaggedShiftKind)(hj:j=.horizontalForward∨j=.verticalForward):=actualPalmBallisticPhysicalCutBothRealBound D lam T q α ρ hlam hT hα (by linarith) hρ hρ1 p hp hpos hx hy v j hj f hf
  have hY:=actualPalmBallisticPhysicalCommonBothRealBound D lam T q α ρ c γ eps hlam hT hα hα1 hq hc hγ hγ1 heps hρ hρ1 p hp hpos hx hy v (0,0) f hf
  have h1:=actualBallisticAdjacentLinearCombination D ρ p (fun k=>u (k+1)) (fun k=>H (k+1)) _ _ _ _ _ _ hB.1
    (fun j=>(hO j).1) hV.1 (fun j hj=>(hR j hj).1) hY.1
  have h2:=actualBallisticAdjacentLinearCombination D ρ p (fun k=>H k) (fun k=>u (k+2)) _ _ _ _ _ _ hB.2
    (fun j=>(hO j).2) hV.2 (fun j hj=>(hR j hj).2) hY.2
  apply (add_le_add h1 h2).trans_eq
  change R*Real.sqrt (E.toReal*Z.toReal)+‖d/(ρ:ℂ)‖*(Real.sqrt K.toReal*Real.sqrt ((eps*Z.toReal+C.toReal^2/(4*eps)*A.toReal+G*E.toReal)*Z.toReal))+
    (R*Real.sqrt (E.toReal*Z.toReal)+‖d/(ρ:ℂ)‖*(Real.sqrt J.toReal*Real.sqrt (E.toReal*Z.toReal)))=_
  ring

#print axioms actualBallisticAdjacentLinearCombination
#print axioms actualPalmBallisticAdjacentBothRemainderBound
end
end ASEPTwoPin
