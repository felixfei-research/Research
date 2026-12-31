import GarrigueProbeEnergySum
import GarrigueColumnNormTransfer

noncomputable section
open scoped BigOperators
namespace GarrigueFull
variable {V H K:Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι I:Type*} [Fintype I]

theorem columnGraphNorm_decompose (T:V→L[ℂ] H) (F:I→V→L[ℂ] K)
    (h:∀ z,‖z‖^2=‖T z‖^2+∑ i:I,‖F i z‖^2) (p:lp (fun _:ι=>V) 2) :
    ‖p‖^2=‖hilbertColumnMap T p‖^2+columnProbeEnergy F p := by
  rw [hilbertColumn_norm_sq,hilbertColumn_norm_sq,←columnProbeEnergy_tsum]
  simp_rw [h]
  rw [(ensembleMap_summable T _ (hilbertColumn_summable p)).tsum_add
    (finite_tsum_sum (fun i:I=>fun j:ι=>‖F i (p j)‖^2)
      (fun i=>ensembleMap_summable (F i) _ (hilbertColumn_summable p)) Finset.univ).1]
  rfl

#print axioms columnGraphNorm_decompose
end GarrigueFull
