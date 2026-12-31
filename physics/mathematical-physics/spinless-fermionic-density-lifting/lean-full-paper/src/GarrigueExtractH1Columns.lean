import GarrigueExtractH1Graph
import GarrigueColumnDensityLimit

set_option maxHeartbeats 4000000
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
local notation "L" => Lp ℂ 2 (volume:Measure X)
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

theorem extractedGraph_norm_square {Ω:Set X} (z:Z) (hz:z∈actualH1ZeroSet Ω)
    (ha:∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x:X ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x) (j:κ) :
    ‖graphExtractOne z hz ha j‖^2=‖purifyCoord j z.1‖^2+∑ i:I,‖purifyCoord j (z.2 i)‖^2 := by
  rw [complexFermionGraph_norm_square,graphExtractOne_value]
  congr 1

theorem extractedGraph_summable {Ω:Set X} (z:Z) (hz:z∈actualH1ZeroSet Ω)
    (ha:∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x:X ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x) :
    Summable (fun j:κ=>‖graphExtractOne z hz ha j‖^2) := by
  simp_rw [extractedGraph_norm_square]
  refine (purifyCoord_summable z.1).add ?_
  classical
  have h (s:Finset I):Summable (fun j:κ=>∑ i∈s,‖purifyCoord j (z.2 i)‖^2) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (summable_zero : Summable (fun _ : κ => (0:ℝ)))
    | @insert i s hi hS =>
      simpa only [Finset.sum_insert hi] using (purifyCoord_summable (z.2 i)).add hS
  exact h Finset.univ

def extractH1Columns {Ω:Set X} (z:Z) (hz:z∈actualH1ZeroSet Ω)
    (ha:∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x:X ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x) : lp (fun _:κ=>V Ω) 2 :=
  hilbertColumns (fun j=>graphExtractOne z hz ha j) (extractedGraph_summable z hz ha)

theorem extractH1Columns_value {Ω:Set X} (z:Z) (hz:z∈actualH1ZeroSet Ω)
    (ha:∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x:X ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x) :
    hilbertColumnMap (complexFermionValueMap Ω) (extractH1Columns z hz ha)=extractColumns z.1 := by
  apply lp.ext
  funext j
  exact graphExtractOne_value z hz ha j

theorem extractH1Columns_jet {Ω:Set X} (z:Z) (hz:z∈actualH1ZeroSet Ω)
    (ha:∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x:X ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x) (i:I) :
    hilbertColumnMap (complexFermionJetMap Ω i) (extractH1Columns z hz ha)=extractColumns (z.2 i) := by
  apply lp.ext
  funext j
  exact graphExtractOne_jet z hz ha j i

theorem extractH1Columns_purified {Ω:Set X} (z:Z) (hz:z∈actualH1ZeroSet Ω)
    (ha:∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x:X ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x) :
    purifiedGraph (extractH1Columns z hz ha)=z := by
  apply Prod.ext
  · change purifyColumns (hilbertColumnMap (complexFermionValueMap Ω) (extractH1Columns z hz ha))=z.1
    rw [extractH1Columns_value,purify_extract]
  · funext i
    change purifyColumns (hilbertColumnMap (complexFermionJetMap Ω i) (extractH1Columns z hz ha))=z.2 i
    rw [extractH1Columns_jet,purify_extract]

#print axioms extractedGraph_summable
#print axioms extractH1Columns_purified
end GarrigueFull
