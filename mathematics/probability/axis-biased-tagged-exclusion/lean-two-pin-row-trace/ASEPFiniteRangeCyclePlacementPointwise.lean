import ASEPFiniteRangeCyclePlacementSupport
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeDirectionTestSum {E:Type*} [AddCommMonoid E] (V:Finset Site) (z:Site)
    (F:ActualPalmObservable) (η:Site→Bool) (φ:ℂ→E):E:=
  (∑x∈actualPalmBulkAffectedSites V z,φ (F (asepFiniteRangeArrowUpdate (z,some x) η)-F η))+
    φ (F (asepFiniteRangeArrowUpdate (z,none) η)-F η)

theorem asepFiniteRangeCyclePlacementPairPointwise {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (hne:∀i,v i≠v (e i)) (V:Finset Site)
    (f g:ActualPalmObservable) (hg:actualPalmObservableSupport V g) (η:Site→Bool):
    (∑b∈asepFiniteRangeCyclePlacements v e V,asepFiniteRangeCyclePhysicalPairAt v e b f g η)=
      ∑i,asepFiniteRangeDirectionTestSum V (v (e i)-v i) g η (fun z=>star (f η)*z):=by
  unfold asepFiniteRangeCyclePhysicalPairAt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact asepFiniteRangeCyclePlacementTestSum v e hne V g hg i η (fun z=>star (f η)*z) (mul_zero _)

theorem asepFiniteRangeCyclePlacementEnergyPointwise {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (hne:∀i,v i≠v (e i)) (V:Finset Site)
    (f:ActualPalmObservable) (hf:actualPalmObservableSupport V f) (η:Site→Bool):
    (∑b∈asepFiniteRangeCyclePlacements v e V,asepFiniteRangeCyclePhysicalEnergyAt v e b f η)=
      ∑i,asepFiniteRangeDirectionTestSum V (v (e i)-v i) f η (fun z=>‖z‖^2):=by
  unfold asepFiniteRangeCyclePhysicalEnergyAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact asepFiniteRangeCyclePlacementTestSum v e hne V f hf i η (fun z=>‖z‖^2) (by simp)

#print axioms asepFiniteRangeCyclePlacementPairPointwise
#print axioms asepFiniteRangeCyclePlacementEnergyPointwise
end
end ASEPTwoPin
