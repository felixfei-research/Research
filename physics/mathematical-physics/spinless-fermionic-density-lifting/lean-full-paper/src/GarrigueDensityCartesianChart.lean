import GarrigueActualEuclideanChart
import GarrigueColumnDensityLimit

set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "X" => (Fin (N+1)→E)
local notation "Y" => PhysicalConfig d N

def tailEuclideanToCartesian (N d:ℕ) : (Fin N→PhysicalPoint d) ≃ᵐ (Fin N→Fin (d+1)→ℝ) :=
  MeasurableEquiv.piCongrRight fun _=>(EuclideanSpace.measurableEquiv (Fin (d+1)))

theorem tailEuclideanToCartesian_preserving :
    MeasurePreserving (tailEuclideanToCartesian N d) volume volume :=
  measurePreserving_pi (fun _:Fin N=>(volume:Measure P)) _ (fun _=>EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1)))

theorem physicalEuclidean_cons (x:P) (y:Fin N→P) :
    physicalEuclideanCLE.symm (Fin.cons x y)=
      Fin.cons ((actualCartesianEuclidean d).symm x) (tailEuclideanToCartesian N d y) := by
  funext i j
  refine Fin.cases ?_ (fun k=>?_) i
  · rw [physicalEuclideanCLE_symm_apply,Fin.cons_zero,Fin.cons_zero]
    rfl
  · rw [physicalEuclideanCLE_symm_apply,Fin.cons_succ,Fin.cons_succ]
    rfl

theorem cartesianDensity_euclidean (U:X→ℝ) (x:P) :
    physicalOneBodyIntensity volume (fun y:Y=>U (physicalEuclideanCLE.symm y)) x =
      ((N+1:ℕ):ℝ)*(∫ y:Fin N→E,U (Fin.cons ((actualCartesianEuclidean d).symm x) y)) := by
  unfold physicalOneBodyIntensity firstMarginalIntensity
  simp_rw [physicalEuclidean_cons]
  change ((N+1:ℕ):ℝ)*(∫ y:Fin N→P,U (Fin.cons ((actualCartesianEuclidean d).symm x) (tailEuclideanToCartesian N d y)))=_
  congr 1
  exact tailEuclideanToCartesian_preserving.integral_comp (tailEuclideanToCartesian N d).measurableEmbedding (fun y:Fin N→E=>U (Fin.cons ((actualCartesianEuclidean d).symm x) y))

#print axioms physicalEuclidean_cons
#print axioms cartesianDensity_euclidean
end GarrigueFull
