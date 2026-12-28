import ASEPActualPalmTaggedCylinderEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCylinderEnergyComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    min (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8)) *
      (∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction g n))≤250*actualPalmCylinderCarreDuChamp ρ p V g ∧
    actualPalmCylinderCarreDuChamp ρ p V g≤
      (40*max (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))
       +4*(∑i:Fin 4,ENNReal.ofReal (p i/2)))*
      (∑'n:ℕ,((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n (actualCloudDegreeRestriction g n)):=by
  rw [actualPalmCylinderCarreDuChampExact ρ hρ hρ1 p hp V g hG]
  exact actualPalmSymmetricCoefficientComparison ρ hρ.le hρ1.le _ _ _ _

#print axioms actualPalmCylinderEnergyComparison
end
end ASEPTwoPin
