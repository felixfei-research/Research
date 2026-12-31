import GarriguePurifiedGraphGeneric
import GarrigueExtractH1Columns

set_option maxHeartbeats 1800000
noncomputable section
open scoped ENNReal Topology BigOperators
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ} {κ:Type*} [DecidableEq κ] [Countable κ]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => (complexFermionGraph (N:=N) (d:=d))
local notation "K" => lp (fun _:κ=>ℂ) 2
local notation "Z" => ActualH1Ambient N d K
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

theorem purifiedGraph_norm_sq {Ω:Set X} (p:lp (fun _:κ=>V Ω) 2) :
    ‖p‖^2=‖(purifiedGraph (N:=N) (d:=d) p).1‖^2+∑ i:I,‖(purifiedGraph (N:=N) (d:=d) p).2 i‖^2 :=
  genericPurifiedGraph_norm_sq (complexFermionValueMap (N:=N) (d:=d) Ω)
    (complexFermionJetMap (N:=N) (d:=d) Ω) (fun z=>complexFermionGraph_norm_square z) p

theorem purifiedGraph_strong_inverse {Ω:Set X} (p:ℕ→lp (fun _:κ=>V Ω) 2) (q:lp (fun _:κ=>V Ω) 2)
    (h:Tendsto (fun n=>purifiedGraph (N:=N) (d:=d) (p n)) atTop (𝓝 (purifiedGraph q))) :
    Tendsto p atTop (𝓝 q) :=
  genericPurifiedGraph_strong_inverse (complexFermionValueMap (N:=N) (d:=d) Ω)
    (complexFermionJetMap (N:=N) (d:=d) Ω) (fun z=>complexFermionGraph_norm_square z) p q h

theorem purifiedGraph_injective {Ω:Set X} : Function.Injective (purifiedGraph (N:=N) (d:=d) (κ:=κ) (Ω:=Ω)) := by
  intro p q h
  have ht:Tendsto (fun _:ℕ=>p) atTop (𝓝 q) := by
    apply purifiedGraph_strong_inverse (fun _=>p) q
    rw [h]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (tendsto_const_nhds (x:=p)) ht

#print axioms purifiedGraph_norm_sq
#print axioms purifiedGraph_strong_inverse
#print axioms purifiedGraph_injective
end GarrigueFull
