import GarriguePurifiedAlternating
import GarrigueColumnNormTransfer
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Topology BigOperators
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ} {κ:Type*} [DecidableEq κ] [Countable κ]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => complexFermionGraph
local notation "K" => lp (fun _:κ=>ℂ) 2
local notation "Z" => ActualH1Ambient N d K
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K


theorem purifiedGraph_mass {Ω:Set X} (p:lp (fun _:κ=>V Ω) 2) :
    (∫ x,‖(purifiedGraph (N:=N) (d:=d) p).1 x‖^2)=‖physicalGraphColumns (N:=N) (d:=d) p‖^2 := by
  let T:=complexFermionValueMap (N:=N) (d:=d) Ω
  let S:=euclideanFermionValueCLM (N:=N) (d:=d) Ω
  calc
    _=‖purifyColumns (hilbertColumnMap T p)‖^2:=Lp_square_integral_real _
    _=‖hilbertColumnMap T p‖^2:=congrArg (fun t:ℝ=>t^2) (purifyColumns_norm _)
    _=‖hilbertColumnMap S p‖^2:=hilbertColumnMap_sq_eq T S (fun z=>(euclideanFermionValueCLM_norm z).symm) p

#print axioms purifiedGraph_mass
end GarrigueFull
