import GarriguePureSpinlessGraph
import GarrigueDensityStateEuclidean

set_option maxHeartbeats 1100000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "S" => ActualSpinlessState m d ℂ
local notation "R" => ActualDensityState m d

theorem pureState_density_chart {Ω:Set E} (hΩ:IsOpen Ω) (s:S Ω) :
    pureGraphDensity (N:=m+1) (d:=d) (pureGraphOfState s)=ᵐ[volume]
      fun x:P=>euclideanDensityRoot (spinlessDensityMap hΩ s) x^2 := by
  have hEq:=spinless_density_energy_correspondence hΩ s
  have hC:MeasurePreserving (actualCartesianEuclidean d).symm volume volume:=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))
  have hE:=hC.quasiMeasurePreserving.ae hEq
  let U:(Fin (m+2)→E)→ℝ:=fun x=>‖s.val.1 x‖^2
  have he:complexConfigurationProbability (euclideanFermionValue (pureGraphOfState s))=
      fun y=>U (physicalEuclideanCLE.symm y) := by
    funext y
    change Complex.normSq ((complexFermionClass (pureGraphOfState s)).1 (physicalEuclideanCLE.symm y))=_
    rw [pureGraphOfState_class,Complex.normSq_eq_norm_sq]
  unfold pureGraphDensity actualComplexPhysicalDensity
  rw [he]
  filter_upwards [hE] with x hx
  rw [cartesianDensity_euclidean]
  exact hx.symm

theorem pureState_density_eq {Ω:Set E} (hΩ:IsOpen Ω) (s:S Ω) (r:R Ω)
    (hρ:pureGraphDensity (N:=m+1) (d:=d) (pureGraphOfState s)=ᵐ[volume] fun x:P=>euclideanDensityRoot r x^2) :
    spinlessDensityMap hΩ s=r := by
  let t:=spinlessDensityMap hΩ s
  have hE:∀ᵐ x:P ∂volume,euclideanDensityRoot t x^2=euclideanDensityRoot r x^2 :=
    (pureState_density_chart hΩ s).symm.trans hρ
  have hC:MeasurePreserving (actualCartesianEuclidean d) volume volume :=
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))).symm _
  have he:=hC.quasiMeasurePreserving.ae hE
  apply densityState_eq_of_squared_rep
  filter_upwards [he] with x hx
  change ((actualDensityRep t).f ((actualCartesianEuclidean d).symm (actualCartesianEuclidean d x)))^2=
    ((actualDensityRep r).f ((actualCartesianEuclidean d).symm (actualCartesianEuclidean d x)))^2 at hx
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hx

#print axioms pureState_density_chart
#print axioms pureState_density_eq
end GarrigueFull
