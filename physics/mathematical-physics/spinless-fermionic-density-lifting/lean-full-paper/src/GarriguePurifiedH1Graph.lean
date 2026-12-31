import GarriguePhysicalColumnDensity
import GarrigueColumnPurificationOnto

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

def purifiedGraph {Ω:Set X} (p:lp (fun _:κ=>V Ω) 2) : Z :=
  (purifyColumns (hilbertColumnMap (complexFermionValueMap Ω) p),
   fun i=>purifyColumns (hilbertColumnMap (complexFermionJetMap Ω i) p))

def graphSingle {Ω:Set X} (p:lp (fun _:κ=>V Ω) 2) (j:κ) : Z :=
  actualGraphMap ((lp.singleContinuousLinearMap ℂ (fun _:κ=>ℂ) 2 j).restrictScalars ℝ) (complexFermionClass (p j))

theorem graphSingle_mem {Ω:Set X} (p:lp (fun _:κ=>V Ω) 2) (j:κ) : graphSingle p j∈actualH1ZeroSet Ω :=
  actualGraphMap_H1 _ (complexFermionClass_H1 (p j))

theorem graphSingle_fst {Ω:Set X} (p:lp (fun _:κ=>V Ω) 2) j :
    (graphSingle p j).1=purifySingleCLM j (complexFermionValueMap Ω (p j)) := rfl

theorem graphSingle_snd {Ω:Set X} (p:lp (fun _:κ=>V Ω) 2) j i :
    (graphSingle p j).2 i=purifySingleCLM j (complexFermionJetMap Ω i (p j)) := rfl

theorem purifiedGraph_mem {Ω:Set X} (p:lp (fun _:κ=>V Ω) 2) : purifiedGraph p∈actualH1ZeroSet Ω := by
  have hF:∀ s:Finset κ,(∑ j∈s,graphSingle p j)∈actualH1ZeroSet Ω := fun s=>
    (actualH1ZeroSubmodule Ω).sum_mem (fun j _=>graphSingle_mem p j)
  have ht:Tendsto (fun s:Finset κ=>∑ j∈s,graphSingle p j) atTop (𝓝 (purifiedGraph p)) := by
    rw [Prod.tendsto_iff]
    constructor
    · have h:HasSum (fun j=>purifySingleCLM j (complexFermionValueMap Ω (p j))) (purifiedGraph p).1 :=
        (purify_summable (hilbertColumnMap (complexFermionValueMap Ω) p)).hasSum
      have hT : Tendsto (fun s:Finset κ=>∑ j∈s,purifySingleCLM j (complexFermionValueMap Ω (p j))) atTop (𝓝 (purifiedGraph p).1) := h
      apply hT.congr
      intro s
      rw [Prod.fst_sum]
      exact Finset.sum_congr rfl fun j _=>(graphSingle_fst p j).symm
    · apply tendsto_pi_nhds.mpr
      intro i
      have h:HasSum (fun j=>purifySingleCLM j (complexFermionJetMap Ω i (p j))) ((purifiedGraph p).2 i) :=
        (purify_summable (hilbertColumnMap (complexFermionJetMap Ω i) p)).hasSum
      have hT : Tendsto (fun s:Finset κ=>∑ j∈s,purifySingleCLM j (complexFermionJetMap Ω i (p j))) atTop (𝓝 ((purifiedGraph p).2 i)) := h
      apply hT.congr
      intro s
      simp only [Prod.snd_sum,Finset.sum_apply,graphSingle_snd]
  exact (actual_H1_zero_closed Ω).mem_of_tendsto ht (Eventually.of_forall hF)
#print axioms purifiedGraph_mem
end GarrigueFull
