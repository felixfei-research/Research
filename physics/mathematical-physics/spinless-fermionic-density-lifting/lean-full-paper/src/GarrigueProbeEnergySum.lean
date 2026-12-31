import GarrigueColumnProbeEnergy
import GarrigueFiniteTsum

noncomputable section
open scoped BigOperators
namespace GarrigueFull
variable {V K:Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι:Type*} {I J:Type*} [Fintype I] [Fintype J]

theorem columnProbeEnergy_tsum (F:I→V→L[ℂ] K) (p:lp (fun _:ι=>V) 2) :
    (∑' j,∑ i:I,‖F i (p j)‖^2)=columnProbeEnergy F p := by
  unfold columnProbeEnergy
  simp_rw [hilbertColumn_norm_sq]
  exact (finite_tsum_sum (fun i:I=>fun j:ι=>‖F i (p j)‖^2)
    (fun i=>ensembleMap_summable (F i) _ (hilbertColumn_summable p)) Finset.univ).2

theorem columnProbeEnergy_sum_elim_le (F:I→V→L[ℂ] K) (G:J→V→L[ℂ] K) (p:lp (fun _:ι=>V) 2) :
    columnProbeEnergy F p≤columnProbeEnergy (Sum.elim F G) p := by
  unfold columnProbeEnergy
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _)

#print axioms columnProbeEnergy_tsum
#print axioms columnProbeEnergy_sum_elim_le
end GarrigueFull
