import GarriguePurificationPermutation
import GarriguePurifiedH1Graph
import GarrigueColumnDensityLimit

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


theorem purifiedGraph_alternating {Ω:Set X} (p:lp (fun _:κ=>V Ω) 2)
    (σ:Equiv.Perm (Fin (N+1))) : ∀ᵐ x:X ∂volume,
    (purifiedGraph (N:=N) (d:=d) p).1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • (purifiedGraph (N:=N) (d:=d) p).1 x :=
  purifyColumns_permute
    (hilbertColumnMap (complexFermionValueMap (N:=N) (d:=d) Ω) p)
    (actualPhysicalPermute σ) (actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving
    (actualRealPermutationSign σ) (fun j=>complexFermionValueMap_alternating (N:=N) (d:=d) (p j) σ)

#print axioms purifiedGraph_alternating
end GarrigueFull
