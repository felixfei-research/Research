import GarrigueDensityCartesianChart
import GarrigueSpinlessDensityBridge

set_option maxHeartbeats 2000000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "R" => ActualDensityState m d

def euclideanDensityRoot {Ω:Set E} (r:R Ω) : P→ℝ :=
  fun x=>(actualDensityRep r).f ((actualCartesianEuclidean d).symm x)

theorem euclideanDensityRoot_memLp {Ω:Set E} (r:R Ω) :
    MemLp (euclideanDensityRoot r) 2 volume :=
  (actualDensityRep r).fMem.comp_measurePreserving ((EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))))

theorem euclideanDensityRoot_measurable {Ω:Set E} (r:R Ω) : Measurable (euclideanDensityRoot r) :=
  (actualDensityRep r).fMeasure.comp (actualCartesianEuclidean d).symm.continuous.measurable

theorem euclideanDensityRoot_mass {Ω:Set E} (r:R Ω) :
    (∫ x,euclideanDensityRoot r x^2)=((m+2:ℕ):ℝ) := by
  change (∫ x:P,((actualDensityRep r).f ((actualCartesianEuclidean d).symm x))^2)=_
  have he:MeasurePreserving (actualCartesianEuclidean d).symm volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))
  rw [he.integral_comp (actualCartesianEuclidean d).symm.toHomeomorph.measurableEmbedding
    (fun x:E=>(actualDensityRep r).f x^2)]
  exact (actual_density_rep_spec r).2.2.2

theorem euclideanDensityRoot_strong {Ω:Set E} (r:ℕ→R Ω) (r₀:R Ω)
    (hr:Tendsto (fun n=>(r n).val) atTop (𝓝 r₀.val)) :
    Tendsto (fun n=>∫ x,(euclideanDensityRoot (r n) x-euclideanDensityRoot r₀ x)^2) atTop (𝓝 0) := by
  have h: Tendsto r atTop (𝓝 r₀):=tendsto_subtype_rng.mpr hr
  have hC:MeasurePreserving (actualCartesianEuclidean d).symm volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))
  apply (actual_density_rep_strong h).1.congr
  intro n
  exact (hC.integral_comp (actualCartesianEuclidean d).symm.toHomeomorph.measurableEmbedding
    (fun x:E=>((actualDensityRep (r n)).f x-(actualDensityRep r₀).f x)^2)).symm

theorem densityState_eq_of_squared_rep {Ω:Set E} (r s:R Ω)
    (h:∀ᵐ x ∂volume,((actualDensityRep r).f x)^2=((actualDensityRep s).f x)^2) : r=s := by
  have hEq:(actualDensityRep r).f=ᵐ[volume](actualDensityRep s).f := by
    filter_upwards [h] with x hx
    exact le_antisymm (le_of_sq_le_sq hx.le ((actual_density_rep_spec s).2.1 x))
      (le_of_sq_le_sq hx.ge ((actual_density_rep_spec r).2.1 x))
  have hE:=actual_root_class_eq_of_value (actualDensityRep r) (actualDensityRep s) hEq
  rw [(actual_density_rep_spec r).2.2.1,(actual_density_rep_spec s).2.2.1] at hE
  exact Subtype.ext hE

#print axioms euclideanDensityRoot_mass
#print axioms euclideanDensityRoot_strong
#print axioms densityState_eq_of_squared_rep
end GarrigueFull
