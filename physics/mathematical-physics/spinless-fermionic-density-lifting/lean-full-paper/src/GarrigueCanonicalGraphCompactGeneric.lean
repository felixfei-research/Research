import GarrigueCanonicalGraphSequence

noncomputable section
open scoped InnerProductSpace Topology
open Filter
namespace GarrigueFull
variable {H V:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι κ:Type*}

def canonicalGraphCompactData (J:V→L[ℂ] H) (p:ℕ→lp (fun _:ι=>V) 2) (κ:Type*) : Prop :=
  ∃ q:ℕ→lp (fun _:κ=>V) 2,∃ u:lp (fun _:κ=>H) 2,∃ φ:ℕ→ℕ,
    StrictMono φ ∧ (∀ n,ensembleOperator (q n)=ensembleOperator (p n)) ∧
    (∀ n,‖q n‖=‖p n‖) ∧ Tendsto (fun n=>hilbertColumnMap J (q (φ n))) atTop (𝓝 u)

theorem canonicalGraph_compact_lifted (J:V→L[ℂ] H) (hJ:Function.Injective J)
    (p:ℕ→lp (fun _:ι=>V) 2) (b:HilbertBasis κ ℂ H) (hm:∀ n,‖hilbertColumnMap J (p n)‖^2=1)
    (hcompact:∀ (A:ℕ→H→L[ℂ] H) (hA:∀ n,(A n).adjoint=A n)
       (hEq:∀ n,(A n).comp (A n)=ensembleOperator (hilbertColumnMap J (p n)))
       (hs:∀ n,Summable (fun j=>‖A n (b j)‖^2)) (hMass:∀ n,(∑' j,‖A n (b j)‖^2)=1),
       ∃ u:lp (fun _:κ=>H) 2,∃ φ:ℕ→ℕ,StrictMono φ ∧
       Tendsto (fun n=>canonicalColumns b (A (φ n)) (hs (φ n))) atTop (𝓝 u)) :
    canonicalGraphCompactData J p κ := by
  obtain ⟨A,hA,hs,hEq,hMass,q,hq,hCov,hN⟩:=canonicalGraph_sequence J hJ p b hm
  obtain ⟨u,φ,hφ,hu⟩:=hcompact A hA hEq hs hMass
  exact ⟨q,u,φ,hφ,hCov,hN,hu.congr fun n=>(hq (φ n)).symm⟩

#print axioms canonicalGraph_compact_lifted
end GarrigueFull
