import GarriguePurifiedMass
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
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


def purifiedSpinlessState {m:ℕ} {Ω:Set (Fin (d+1)→ℝ)}
    (p:lp (fun _:κ=>complexFermionGraph (N:=m+1) (d:=d) (actualPhysicalProductDomain (m+1) Ω)) 2)
    (hm:‖physicalGraphColumns (N:=m+1) (d:=d) p‖^2=1) : ActualSpinlessState m d K Ω :=
  ⟨purifiedGraph (N:=m+1) (d:=d) p,purifiedGraph_mem p,(purifiedGraph_mass p).trans hm,purifiedGraph_alternating p⟩

#print axioms purifiedSpinlessState
end GarrigueFull
