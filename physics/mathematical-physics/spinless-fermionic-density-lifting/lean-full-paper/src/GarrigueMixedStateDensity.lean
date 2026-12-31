import GarriguePurifiedState
import GarriguePurifiedDensityChart
import GarrigueDensityStateEuclidean

set_option maxHeartbeats 1400000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))
local notation "K" => lp (fun _:κ=>ℂ) 2
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

theorem purifiedSpinless_density_chart {Ω:Set E} (hΩ:IsOpen Ω)
    (p:lp (fun _:κ=>V (actualPhysicalProductDomain (m+1) Ω)) 2)
    (hm:‖physicalGraphColumns (N:=m+1) (d:=d) p‖^2=1) :
    physicalColumnDensity (N:=m+1) (d:=d) p=ᵐ[volume]
      fun x:P=>euclideanDensityRoot (spinlessDensityMap hΩ (purifiedSpinlessState p hm)) x^2 := by
  let s:=purifiedSpinlessState p hm
  have hEq:=spinless_density_energy_correspondence hΩ s
  have hC:MeasurePreserving (actualCartesianEuclidean d).symm volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))
  have hE:=hC.quasiMeasurePreserving.ae hEq
  refine (physicalColumnDensity_cartesian (N:=m+1) (d:=d) p).trans ?_
  filter_upwards [hE] with x hx
  change actualSpinlessPhysicalDensity (m:=m) (fun y=>s.val.1 y) ((actualCartesianEuclidean d).symm x)=
    euclideanDensityRoot (spinlessDensityMap hΩ s) x^2
  exact hx.symm

theorem purifiedSpinless_density_eq {Ω:Set E} (hΩ:IsOpen Ω)
    (p:lp (fun _:κ=>V (actualPhysicalProductDomain (m+1) Ω)) 2)
    (hm:‖physicalGraphColumns (N:=m+1) (d:=d) p‖^2=1)
    (r:ActualDensityState m d Ω)
    (hρ:physicalColumnDensity (N:=m+1) (d:=d) p=ᵐ[volume] fun x:P=>euclideanDensityRoot r x^2) :
    spinlessDensityMap hΩ (purifiedSpinlessState p hm)=r := by
  let s:=spinlessDensityMap hΩ (purifiedSpinlessState p hm)
  have hE:∀ᵐ x:P ∂volume,euclideanDensityRoot s x^2=euclideanDensityRoot r x^2 :=
    (purifiedSpinless_density_chart hΩ p hm).symm.trans hρ
  have hC:MeasurePreserving (actualCartesianEuclidean d) volume volume :=
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))).symm _
  have he:=hC.quasiMeasurePreserving.ae hE
  apply densityState_eq_of_squared_rep
  filter_upwards [he] with x hx
  change ((actualDensityRep s).f ((actualCartesianEuclidean d).symm (actualCartesianEuclidean d x)))^2=
    ((actualDensityRep r).f ((actualCartesianEuclidean d).symm (actualCartesianEuclidean d x)))^2 at hx
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hx

#print axioms purifiedSpinless_density_chart
#print axioms purifiedSpinless_density_eq
end GarrigueFull
