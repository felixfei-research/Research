import GarrigueColumnGraphNormGeneric
import GarrigueActualMixedKinetic

set_option maxHeartbeats 900000
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι:Type*}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => (complexFermionGraph (N:=N) (d:=d))

theorem physicalGraph_norm_decompose {Ω:Set X} (z:V Ω) :
    ‖z‖^2=‖euclideanFermionValueCLM (N:=N) (d:=d) Ω z‖^2+physicalKinetic z := by
  rw [euclideanFermionValueCLM_norm]
  exact complexFermionGraph_norm_square z

theorem physicalColumnGraph_norm_decompose {Ω:Set X} (p:lp (fun _:ι=>V Ω) 2) :
    ‖p‖^2=‖physicalGraphColumns (N:=N) (d:=d) p‖^2+(∑' j,physicalKinetic (N:=N) (d:=d) (p j)) := by
  have h:=columnGraphNorm_decompose (euclideanFermionValueCLM (N:=N) (d:=d) Ω)
    (complexFermionJetMap (N:=N) (d:=d) Ω) (fun z=>physicalGraph_norm_decompose z) p
  exact h.trans (congrArg (fun x:ℝ=>‖physicalGraphColumns (N:=N) (d:=d) p‖^2+x)
    (columnProbeEnergy_tsum (complexFermionJetMap (N:=N) (d:=d) Ω) p).symm)

#print axioms physicalGraph_norm_decompose
#print axioms physicalColumnGraph_norm_decompose
end GarrigueFull
