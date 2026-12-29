import ASEPActualPalmHomogeneousBulkRaisingGlobalStrong
import ASEPActualPalmStripCycleCoefficientExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPalmBulkForwardSites:Finset Site:={(1,0),(0,1)}
def actualPalmBulkForwardWeight (p:Fin 4→ℝ) (v:Site):ℂ:=
  if v=(1,0) then (actualPalmTaggedVelocity p 0:ℂ) else (actualPalmTaggedVelocity p 1:ℂ)

def actualPalmNonStripRaisingPair (ρ:ℝ) (p:Fin 4→ℝ) (u g:GlobalCloudL2):ℂ:=
  (ρ:ℂ)*actualBulkPureRaisingWeightedPair ρ actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) u g+
    actualRemovedRaisingPair ρ p u g

theorem actualPalmBulkForwardNeighbors (v:Site) (hv:v∈actualPalmBulkForwardSites):v≠(0,0)∧neighbor (0,0) v:=by
  simp [actualPalmBulkForwardSites] at hv
  rcases hv with rfl|rfl <;> norm_num [neighbor]

theorem actualPalmNonStripRaisingCylinderExact (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (V W:Finset Site) (u g:GlobalCloudL2)
    (hU:∀B,¬B⊆V→u B=0) (hG:∀B,¬B⊆W→g B=0):
    (2*(ρ:ℂ))*actualCylinderCoefficientInner g
      (fun B=>(actualPalmCylinderGenerator ρ p V u B-actualPalmCylinderReflectedGenerator ρ p V u B)/2)=
      actualPalmNonStripRaisingPair ρ p u g+
        ((ρ*actualPalmTaggedVelocity p 1:ℝ):ℂ)*actualStripCyclePair ρ hρ hρ1 g u:=by
  unfold actualPalmNonStripRaisingPair actualBulkPureRaisingWeightedPair actualRemovedRaisingPair
  rw [actualStripCyclePairCoefficientExact ρ hρ hρ1 V W g u hG hU]
  simp only [actualPalmBulkForwardSites,Finset.sum_insert (show (1,0)∉({(0,1)}:Finset Site) by decide),Finset.sum_singleton,
    actualPalmBulkForwardWeight,if_pos rfl,if_neg (show ((0,1):Site)≠(1,0) by decide)]
  simp_rw [actualCylinderCoefficientInnerFiniteLeft W g _ hG]
  simp only [if_true,mul_add,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B hB
  rw [actualPalmFullPureSkewDecomposition ρ p V u hU B,actualPalmRemovedConnectorWeightedAxes]
  rw [Fin.sum_univ_two]
  obtain ⟨h0,h1⟩:=actualPalmTaggedVelocityAxes p
  simp [h0,h1,actualPalmAxisForward]
  ring

#print axioms actualPalmBulkForwardNeighbors
#print axioms actualPalmNonStripRaisingCylinderExact
end
end ASEPTwoPin
