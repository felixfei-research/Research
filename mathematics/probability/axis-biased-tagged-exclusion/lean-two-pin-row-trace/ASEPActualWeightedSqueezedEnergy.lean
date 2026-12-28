import ASEPActualSqueezeEnergyComparison
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical

def actualWeightedSqueezedEnergy (r:Site→Site→ℝ≥0∞) (n:ℕ) (f:Finset Site→ℂ):ℝ≥0∞:=
  ∑' p:Site×Site,if squeezedNeighbor p.1 p.2 then r p.1 p.2*actualBondEnergy n f p.1 p.2 else 0

theorem actualWeightedSqueezedBounds (r:Site→Site→ℝ≥0∞) (lo hi:ℝ≥0∞)
    (hl:∀ a b : Site, squeezedNeighbor a b → lo ≤ r a b) (hh:∀ a b : Site, squeezedNeighbor a b → r a b ≤ hi)
    (n:ℕ) (f:Finset Site→ℂ):
    lo*squeezedExchangeEnergy n f≤actualWeightedSqueezedEnergy r n f∧
      actualWeightedSqueezedEnergy r n f≤hi*squeezedExchangeEnergy n f:=by
  unfold actualWeightedSqueezedEnergy squeezedExchangeEnergy actualRelationEnergy
  rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
  constructor <;> apply ENNReal.tsum_le_tsum <;> intro p <;> by_cases h:squeezedNeighbor p.1 p.2
  · simp only [h,if_true];exact mul_le_mul_right' (hl _ _ h) _
  · simp [h]
  · simp only [h,if_true];exact mul_le_mul_right' (hh _ _ h) _
  · simp [h]

def actualNearestSymmetricRate (rx ry:ℝ≥0∞) (a b:Site):ℝ≥0∞:=
  if (unSqueezeSite a).1=(unSqueezeSite b).1 then ry else rx

theorem actualNearestSymmetricRate_bounds (rx ry:ℝ≥0∞) (a b:Site):
    min rx ry≤actualNearestSymmetricRate rx ry a b ∧ actualNearestSymmetricRate rx ry a b≤max rx ry:=by
  unfold actualNearestSymmetricRate
  split_ifs
  · exact ⟨min_le_right _ _,le_max_right _ _⟩
  · exact ⟨min_le_left _ _,le_max_left _ _⟩

theorem actualNearestSymmetricCoefficientEnergy (rx ry:ℝ≥0∞) (n:ℕ) (f:Finset Site→ℂ):
    min rx ry*(complexExchangeEnergy n f)≤250*actualWeightedSqueezedEnergy (actualNearestSymmetricRate rx ry) n f ∧
    actualWeightedSqueezedEnergy (actualNearestSymmetricRate rx ry) n f≤40*max rx ry*complexExchangeEnergy n f:=by
  have h:=actualWeightedSqueezedBounds (actualNearestSymmetricRate rx ry) (min rx ry) (max rx ry)
    (fun a b _=>(actualNearestSymmetricRate_bounds rx ry a b).1) (fun a b _=>(actualNearestSymmetricRate_bounds rx ry a b).2) n f
  have he:=actualSqueezedEnergyComparison n f
  constructor
  · calc
      _≤min rx ry*(250*squeezedExchangeEnergy n f):=mul_le_mul_left' he.2 _
      _=250*(min rx ry*squeezedExchangeEnergy n f):=by ac_rfl
      _≤_:=mul_le_mul_left' h.1 _
  · calc
      _≤max rx ry*squeezedExchangeEnergy n f:=h.2
      _≤max rx ry*(40*complexExchangeEnergy n f):=mul_le_mul_left' he.1 _
      _=_:=by ac_rfl

#print axioms actualNearestSymmetricCoefficientEnergy
end
end ASEPTwoPin
