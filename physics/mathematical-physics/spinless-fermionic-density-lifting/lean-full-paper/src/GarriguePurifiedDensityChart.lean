import GarriguePurifiedH1Graph
import GarrigueDensityCartesianChart

set_option maxHeartbeats 3000000
noncomputable section
open scoped ENNReal
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "X" => (Fin (N+1)→E)
local notation "Y" => PhysicalConfig d N
local notation "V" => complexFermionGraph
local notation "K" => lp (fun _:κ=>ℂ) 2
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

theorem physicalColumns_probability_chart {Ω:Set X} (p:lp (fun _:κ=>V Ω) 2) :
    columnProbability (physicalGraphColumns (N:=N) (d:=d) p)=ᵐ[volume]
      (fun y:Y=>‖(purifiedGraph (N:=N) (d:=d) p).1 (physicalEuclideanCLE.symm y)‖^2) := by
  let a:=hilbertColumnMap (complexFermionValueMap Ω) p
  let b:=physicalGraphColumns (N:=N) (d:=d) p
  have he:∀ᵐ y:Y ∂volume,∀ j:κ,b j y=a j (physicalEuclideanCLE.symm y) :=
    ae_all_iff.mpr fun j=>Lp.coeFn_compMeasurePreserving (complexFermionValueMap Ω (p j)) physicalEuclideanCLE_symm_preserving
  have hp := (physicalEuclideanCLE_symm_preserving (N:=N) (d:=d)).quasiMeasurePreserving.ae (purifyColumns_probability a)
  have ha := (physicalEuclideanCLE_symm_preserving (N:=N) (d:=d)).quasiMeasurePreserving.ae (columnProbability_ae_tsum a)
  filter_upwards [he,hp,ha,columnProbability_ae_tsum b] with y hy hP hA hB
  change columnProbability b y=‖purifyColumns a (physicalEuclideanCLE.symm y)‖^2
  rw [hP,hA,hB]
  congr 1
  funext j
  rw [hy]

theorem physicalColumnDensity_cartesian {Ω:Set X} (p:lp (fun _:κ=>V Ω) 2) :
    physicalColumnDensity (N:=N) (d:=d) p=ᵐ[volume]
      (fun x:P=>((N+1:ℕ):ℝ)*(∫ y:Fin N→E,‖(purifiedGraph (N:=N) (d:=d) p).1 (Fin.cons ((actualCartesianEuclidean d).symm x) y)‖^2)) := by
  let f:= (purifiedGraph (N:=N) (d:=d) p).1
  have hLp:MemLp (fun y:Y=>f (physicalEuclideanCLE.symm y)) 2 volume:=
    (Lp.memLp f).comp_measurePreserving physicalEuclideanCLE_symm_preserving
  have hI := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  have he:=physicalIntensity_ae_congr _ _ (columnProbability_integrable (physicalGraphColumns p)) hI (physicalColumns_probability_chart p)
  exact he.trans (Eventually.of_forall (cartesianDensity_euclidean (fun x:X=>‖f x‖^2)))

#print axioms physicalColumns_probability_chart
#print axioms physicalColumnDensity_cartesian
end GarrigueFull
