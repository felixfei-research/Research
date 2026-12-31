import GarrigueCanonicalGraphCompactGeneric
import GarrigueClosedGraphEnergyLimit

noncomputable section
open scoped InnerProductSpace Topology
open Filter
namespace GarrigueFull
variable {H V:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι κ:Type*}

def canonicalGraphStrongData (J:V→L[ℂ] H) (p:ℕ→lp (fun _:ι=>V) 2) (κ:Type*) (M:ℝ) : Prop :=
  ∃ q:ℕ→lp (fun _:κ=>V) 2,∃ v:lp (fun _:κ=>V) 2,∃ φ:ℕ→ℕ,
    StrictMono φ ∧ (∀ n,ensembleOperator (q n)=ensembleOperator (p n)) ∧
    (∀ n,‖q n‖≤M) ∧ ‖v‖≤M ∧
    Tendsto (fun n=>hilbertColumnMap J (q (φ n))) atTop (𝓝 (hilbertColumnMap J v))

theorem canonicalGraph_strong_limit (J:V→L[ℂ] H) (p:ℕ→lp (fun _:ι=>V) 2)
    (h:canonicalGraphCompactData J p κ) (M:ℝ) (hM:0≤M) (hNorm:∀ n,‖p n‖≤M) :
    canonicalGraphStrongData J p κ M := by
  obtain ⟨q,u,φ,hφ,hCov,hN,hT⟩:=h
  have hQN n:‖q n‖≤M:=(hN n).le.trans (hNorm n)
  obtain ⟨v,hv,hvN⟩:=bounded_graph_limit_mem (hilbertColumnMap J) (fun n=>q (φ n)) u M hM (fun n=>hQN (φ n)) hT
  refine ⟨q,v,φ,hφ,hCov,hQN,hvN,?_⟩
  rwa [hv]

#print axioms canonicalGraph_strong_limit
end GarrigueFull
