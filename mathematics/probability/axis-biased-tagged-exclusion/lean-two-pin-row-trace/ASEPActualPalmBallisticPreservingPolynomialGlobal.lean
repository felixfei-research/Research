import ASEPActualPalmBallisticPinnedFormPolynomial
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

set_option maxHeartbeats 1500000 in
theorem actualPalmBallisticPreservingPolynomialGlobalBound (D:Finset ℕ) (lam T q α ρ:ℝ) (r:ℕ) (L:ℝ≥0∞) (hL:L≠⊤)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:(r:ℝ)/2≤q) (hq0:0≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (F:ℕ→GlobalCloudL2→GlobalCloudL2→ℂ)
    (hF:∀k (u c:GlobalCloudL2),(∀B,B.card≠k+1→u B=0)→(∀B,B.card≠k+1→c B=0)→
        ENNReal.ofReal (‖F k u c‖^2)≤L*((k+2:ℕ):ℝ≥0∞)^r*complexExchangeEnergy (k+1) u*complexExchangeEnergy (k+1) c)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let u:=fun n=>actualCloudDegreeLpRestriction a.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
    let K:=L*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
    ENNReal.ofReal ((∑k∈D,‖F k (u (k+1)) (H k)‖)^2)≤K*E*(∑'k:ℕ,Z k):=by
  intro u x t w ht H Z E K
  have hE:E≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).1
  have hZ:(∑'k:ℕ,Z k)≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT hq0 hα.le hρ hρ1 p hp hpos hx hy v a ha (fun _=>8)).2
  have hK:K≠⊤:=by unfold K;finiteness
  let E₀:=fun k:ℕ=>complexExchangeEnergy (k+1) (u (k+1))
  have hE₀:(∑'k:ℕ,E₀ k)≤E:=ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _
  have hpair(k:ℕ):ENNReal.ofReal (‖F k (u (k+1)) (H k)‖^2)≤K*E₀ k*Z k:=by
    have he:=actualBallisticWeightedTestEnergyBound (k+1) (by omega) lam (t (k+1)) q α ρ r hlam (ht (k+1)) hα.le hq v (u (k+1))
    change ENNReal.ofReal ((x (k+1))^r)*complexExchangeEnergy (k+1) (H k)≤ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)*Z k at he
    have hx0:0≤x (k+1):=by unfold x;positivity
    rw [ENNReal.ofReal_pow hx0,show x (k+1)=((k+2:ℕ):ℝ) by unfold x;push_cast;ring,ENNReal.ofReal_natCast] at he
    apply (hF k (u (k+1)) (H k) (actualCloudDegreeLpHomogeneous a.1 (k+1)) (actualBallisticTestHomogeneous (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1)))).trans
    calc
      _=L*E₀ k*(((k+2:ℕ):ℝ≥0∞)^r*complexExchangeEnergy (k+1) (H k)):=by unfold E₀;ac_rfl
      _≤L*E₀ k*(ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)*Z k):=mul_le_mul_left' he _
      _=_:=by unfold K;ac_rfl
  have hh:=ballisticFinitePairCauchy D K hK E₀ Z (fun k=>‖F k (u (k+1)) (H k)‖)
    (fun k _=>ne_top_of_le_ne_top hE ((ENNReal.le_tsum k).trans hE₀)) (fun k _=>ne_top_of_le_ne_top hZ (ENNReal.le_tsum k))
    (fun _ _=>norm_nonneg _) (fun k _=>hpair k)
  exact hh.trans (mul_le_mul' (mul_le_mul_left' ((ENNReal.sum_le_tsum D).trans hE₀) _) (ENNReal.sum_le_tsum D))

#print axioms actualPalmBallisticPreservingPolynomialGlobalBound
end
end ASEPTwoPin
