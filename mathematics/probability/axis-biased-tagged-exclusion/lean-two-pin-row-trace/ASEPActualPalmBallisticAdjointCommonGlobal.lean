import ASEPActualPalmBallisticAdjointCommonPinPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

set_option maxHeartbeats 2500000 in
theorem actualPalmBallisticAdjointCommonGlobalBound (D:Finset ℕ) (lam T q α ρ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:2≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (anchor:Site) (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let u:=fun n=>actualCloudDegreeLpRestriction a.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let E:=∑'k:ℕ,complexExchangeEnergy (k+2) (u (k+2))
    ENNReal.ofReal ((∑k∈D,‖actualCommonPinDriftPair (k+1) ρ v anchor (H k) (u (k+2)) (actualReferenceVecL2 (u (k+2)))‖)^2)≤
      ENNReal.ofReal (adjointGlobalDegreeConstant α (|ρ| *(∑j:Fin 2,|v j|)))*E*(∑'k:ℕ,Z k):=by
  intro u x t w ht H Z E
  let b:=fun n:ℕ=>u (n+1)
  let Q:=fun n:ℕ=>actualPinSliceVec anchor (b n) (actualReferenceVecL2 (b n))
  let Y:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (Q (k+1))
  let P:=fun k:ℕ=>‖actualCommonPinDriftPair (k+1) ρ v anchor (H k) (u (k+2)) (actualReferenceVecL2 (u (k+2)))‖
  let K:=ENNReal.ofReal (adjointGlobalDegreeConstant α (|ρ| *(∑j:Fin 2,|v j|)))
  have hZ:(∑'k:ℕ,Z k)≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v a ha (fun _=>8)).2
  have hE:E≠⊤:=ne_top_of_le_ne_top ((actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).1)
    (ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h=>Nat.add_right_cancel h:Function.Injective (fun k:ℕ=>k+2)) _)
  have hY: (∑'k:ℕ,Y k)≤K*E:=by
    have hg:=actualAdjointPinAllDegreeGraph lam T q α ρ hlam hT hq hα v anchor (fun n=>b n) (fun n=>actualReferenceVecL2 (b n)) (fun n=>actualPalmReferenceEnergyFinite (n+1) (b n))
    apply le_trans _ hg
    apply ENNReal.tsum_le_tsum;intro k
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hYf:(∑'k:ℕ,Y k)≠⊤:=ne_top_of_le_ne_top (by unfold K;finiteness) hY
  have hP:∀k∈D,ENNReal.ofReal ((P k)^2)≤1*Y k*Z k:=by
    intro k hk
    have h:=actualBallisticAdjointCommonPinPairBound (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v anchor (u (k+1)) (u (k+2)) (actualCloudDegreeLpHomogeneous a.1 (k+2))
    change ENNReal.ofReal (P k)≤(Z k)^(1/2:ℝ)*(Y k)^(1/2:ℝ) at h
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    apply (pow_le_pow_left' h 2).trans_eq
    rw [mul_pow,←ENNReal.rpow_two,←ENNReal.rpow_two,←ENNReal.rpow_mul,←ENNReal.rpow_mul]
    norm_num
    ac_rfl
  have hCS:=ballisticFinitePairCauchy D 1 (by norm_num) Y Z P
    (fun k _=>ne_top_of_le_ne_top hYf (ENNReal.le_tsum k)) (fun k _=>ne_top_of_le_ne_top hZ (ENNReal.le_tsum k)) (fun _ _=>norm_nonneg _) hP
  rw [one_mul] at hCS
  exact hCS.trans (mul_le_mul' ((ENNReal.sum_le_tsum D).trans hY) (ENNReal.sum_le_tsum D))

#print axioms actualPalmBallisticAdjointCommonGlobalBound
end
end ASEPTwoPin
