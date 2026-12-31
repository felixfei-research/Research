import GarrigueEnsemblePushEqual
import GarriguePhysicalCanonicalCompactness
import GarrigueCanonicalGraphLifting
import GarrigueColumnDensityLimit
import GarrigueClosedGraphEnergyLimit

set_option maxHeartbeats 3000000
noncomputable section
open scoped ENNReal BigOperators Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι κ:Type*} [Countable ι] [Countable κ] [DecidableEq κ]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "P" => PhysicalPoint d
local notation "I" => PhysicalAxis d N
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => complexFermionGraph

theorem physicalGraphColumns_covariance_density {Ω:Set X}
    (p:lp (fun _:ι=>V Ω) 2) (q:lp (fun _:κ=>V Ω) 2)
    (h:ensembleOperator (physicalGraphColumns p)=ensembleOperator (physicalGraphColumns q)) :
    physicalColumnDensity p=ᵐ[volume]physicalColumnDensity q :=
  physicalIntensity_ae_congr _ _ (columnProbability_integrable _) (columnProbability_integrable _)
    (columnProbability_equal_of_covariance _ _ h)


theorem physicalGraphColumns_covariance_push {Ω:Set X}
    (p:lp (fun _:ι=>V Ω) 2) (q:lp (fun _:κ=>V Ω) 2)
    (h:ensembleOperator p=ensembleOperator q) :
    ensembleOperator (physicalGraphColumns p)=ensembleOperator (physicalGraphColumns q) :=
  ensembleColumnMap_covariance_equal (euclideanFermionValueCLM Ω) p q h

theorem physicalGraphColumns_mass_covariance {Ω:Set X}
    (p:lp (fun _:ι=>V Ω) 2) (q:lp (fun _:κ=>V Ω) 2)
    (h:ensembleOperator p=ensembleOperator q) :
    ‖physicalGraphColumns p‖^2=‖physicalGraphColumns q‖^2 := by
  obtain ⟨s,b,_⟩:=exists_hilbertBasis ℂ L
  have hc:=physicalGraphColumns_covariance_push p q h
  have hTrace:=ensembleOperator_trace b _ (hilbertColumn_summable (physicalGraphColumns p))
  rw [hc,ensembleOperator_trace b _ (hilbertColumn_summable (physicalGraphColumns q)),
    ←hilbertColumn_norm_sq,←hilbertColumn_norm_sq] at hTrace
  have he:=congrArg ENNReal.toReal hTrace
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using he.symm

#print axioms physicalGraphColumns_covariance_density
#print axioms physicalGraphColumns_covariance_push
#print axioms physicalGraphColumns_mass_covariance
end GarrigueFull
