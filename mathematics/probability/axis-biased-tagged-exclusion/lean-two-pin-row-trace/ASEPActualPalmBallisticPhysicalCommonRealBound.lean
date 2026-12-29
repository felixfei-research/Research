import ASEPActualPalmBallisticBulkWeightedRealBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2500000

theorem actualPalmBallisticPhysicalCommonBothRealBound (D:Finset ℕ) (lam T q α ρ c γ eps:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hα1:α<1) (hq:3≤q) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (heps:0<eps)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (anchor:Site) (f:GlobalCloudL2×GlobalCloudL2) (hf:f∈(actualPalmCylinderGraph ρ p).topologicalClosure):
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
    (∑k∈D,‖actualPalmMergedPinPair ρ v anchor (u (k+1)) (H (k+1))‖)≤
      Real.sqrt K.toReal*Real.sqrt ((eps*Z.toReal+C.toReal^2/(4*eps)*A.toReal+G*E.toReal)*Z.toReal)∧
    (∑k∈D,‖actualPalmMergedPinPair ρ v anchor (H k) (u (k+2))‖)≤Real.sqrt J.toReal*Real.sqrt (E.toReal*Z.toReal):=by
  intro u x t w ht H Z E A C G K J
  have hE:E≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy f hf).1
  have hZ:Z≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v f hf (fun _=>8)).2
  have hA:A≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v f hf (ballisticDegreeRadius c γ)).1
  have hK:K≠⊤:=by unfold K;finiteness
  have hJ:J≠⊤:=by unfold J;finiteness
  let E1:=∑'k:ℕ,complexExchangeEnergy (k+1) (u (k+1))
  let E2:=∑'k:ℕ,complexExchangeEnergy (k+2) (u (k+2))
  have hE1:E1≤E:=ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _
  have hE2:E2≤E:=ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h=>Nat.add_right_cancel h:Function.Injective (fun k:ℕ=>k+2)) _
  let B:=ENNReal.ofReal eps*Z+ENNReal.ofReal (C.toReal^2/(4*eps))*A+ENNReal.ofReal G*E
  have hB:B≠⊤:=by unfold B;finiteness
  have hBR:B.toReal=eps*Z.toReal+C.toReal^2/(4*eps)*A.toReal+G*E.toReal:=by
    unfold B
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal heps.le,ENNReal.toReal_ofReal (by positivity:0≤C.toReal^2/(4*eps)),ENNReal.toReal_ofReal (by unfold G;positivity:0≤G)]
  have hH(k:ℕ):∀B,B.card≠k+1→H k B=0 :=actualBallisticTestHomogeneous _ _ _ _ _ _ _ _ _ _ _ _
  have hU(k:ℕ):∀B,B.card≠k→u k B=0:=actualCloudDegreeLpHomogeneous f.1 k
  have hR:=actualPalmBallisticCommonPinGlobalTestBound D lam T q α ρ c γ eps hlam hT hα hα1 hq hc hγ hγ1 heps hρ hρ1 p hp hpos hx hy v anchor f hf
  have hL:=actualPalmBallisticAdjointCommonGlobalBound D lam T q α ρ hlam hT hα (by linarith) hρ hρ1 p hp hpos hx hy v anchor f hf
  have hR':ENNReal.ofReal ((∑k∈D,‖actualPalmMergedPinPair ρ v anchor (u (k+1)) (H (k+1))‖)^2)≤K*B*Z:=by
    simp_rw [actualPalmMergedPinPair,actualPalmCommonPinMergedPair (n:=_ ) ρ v anchor _ _ (hU _) (hH _)]
    exact hR.trans (mul_le_mul_right' (mul_le_mul_left' (add_le_add_left (mul_le_mul_left' hE1 _) _) _) _)
  have hL':ENNReal.ofReal ((∑k∈D,‖actualPalmMergedPinPair ρ v anchor (H k) (u (k+2))‖)^2)≤J*E*Z:=by
    simp_rw [actualPalmMergedPinPair,actualPalmCommonPinMergedPair (n:=_) ρ v anchor _ _ (hH _) (hU _)]
    exact hL.trans (mul_le_mul_right' (mul_le_mul_left' hE2 _) _)
  constructor
  · rw [←hBR]
    exact actualBallisticFiniteNormReal D _ K B Z hK hB hZ hR'
  · exact actualBallisticFiniteNormReal D _ J E Z hJ hE hZ hL'

#print axioms actualPalmBallisticPhysicalCommonBothRealBound
end
end ASEPTwoPin
