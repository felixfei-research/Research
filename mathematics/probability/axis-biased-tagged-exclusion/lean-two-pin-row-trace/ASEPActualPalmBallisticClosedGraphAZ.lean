import ASEPActualPalmBallisticAllDegreePositiveMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPalmClosedGraphPositiveMassAZFinite (lam T q α ρ:ℝ) (hlam:0<lam) (hT:1≤T) (hq:0≤q) (hα:0≤α)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (δ:ℕ→ℝ):
    let f:=fun n=>actualCloudDegreeLpRestriction a.1 n
    let t:=fun n:ℕ=>T*((n:ℝ)+1)
    let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
    let A:=fun k:ℕ=>actualDegreeBallisticA (k+1) (by omega) lam (δ (k+1)) (f (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ (δ (k+1)) hlam (ht (k+1)) v (f (k+1))
    (∑'k:ℕ,A k)≠⊤∧(∑'k:ℕ,Z k)≠⊤:=by
  intro f t w ht A Z
  have h:=actualPositiveMassAllDegreeAZBound lam T q α ρ hlam hT hq hα v a.1 δ
  have hE: (∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction a.1 n))≠⊤:=
    (actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).1
  exact ⟨ne_top_of_le_ne_top (by finiteness) h.1,ne_top_of_le_ne_top (by finiteness) h.2⟩

#print axioms actualPalmClosedGraphPositiveMassAZFinite
end
end ASEPTwoPin
