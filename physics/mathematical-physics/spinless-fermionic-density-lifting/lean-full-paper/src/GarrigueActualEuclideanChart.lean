import GarrigueComplexAlternatingGraph

set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal
open MeasureTheory Measure Set
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => EuclideanSpace ℝ (Fin (d+1))
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin (N+1)→P)

def physicalEuclideanCLE : X≃L[ℝ] Y :=
  ContinuousLinearEquiv.piCongrRight fun _=>actualCartesianEuclidean d

theorem physicalEuclideanCLE_apply (z:X) (i:Fin (N+1)) (j:Fin (d+1)) :
    physicalEuclideanCLE z i j=z i j := rfl

theorem physicalEuclideanCLE_symm_apply (z:Y) (i:Fin (N+1)) (j:Fin (d+1)) :
    physicalEuclideanCLE.symm z i j=z i j := rfl

theorem physicalEuclideanCLE_preserving :
    MeasurePreserving (physicalEuclideanCLE (N:=N) (d:=d)) volume volume := by
  let T:=physicalEuclideanCLE (N:=N) (d:=d)
  refine ⟨T.continuous.measurable,?_⟩
  change Measure.map T volume=Measure.pi (fun _:Fin (N+1)=>(volume:Measure P))
  symm
  apply Measure.pi_eq
  intro A hA
  rw [Measure.map_apply T.continuous.measurable (MeasurableSet.univ_pi hA)]
  let S (i:Fin (N+1)) := (EuclideanSpace.measurableEquiv (Fin (d+1))).symm ⁻¹' A i
  have hR : T ⁻¹' univ.pi A=univ.pi S := by
    ext z
    simp only [mem_preimage,mem_univ_pi]
    rfl
  rw [hR,volume_pi_pi]
  congr 1
  funext i
  exact ((EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))).symm _).measure_preimage_equiv _

theorem physicalEuclideanCLE_direction (i:Fin (N+1)) (j:Fin (d+1)) :
    physicalEuclideanCLE (actualParticleCoordinateDirection i j)=
      Pi.single i (EuclideanSpace.single j (1:ℝ)) := by
  ext k l
  rw [physicalEuclideanCLE_apply]
  by_cases hk:k=i
  · subst k
    simp [actualParticleCoordinateDirection,Pi.single_apply]
  · simp [actualParticleCoordinateDirection,Pi.single_eq_of_ne hk]

#print axioms physicalEuclideanCLE_preserving
#print axioms physicalEuclideanCLE_direction
end GarrigueFull
