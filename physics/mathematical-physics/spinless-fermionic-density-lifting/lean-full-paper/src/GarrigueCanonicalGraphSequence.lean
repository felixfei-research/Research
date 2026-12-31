import GarrigueCanonicalGraphLifting

noncomputable section
open scoped InnerProductSpace
namespace GarrigueFull
variable {H V:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι κ:Type*}

theorem canonicalGraph_sequence (J:V→L[ℂ] H) (hJ:Function.Injective J)
    (p:ℕ→lp (fun _:ι=>V) 2) (b:HilbertBasis κ ℂ H) (hm:∀ n,‖hilbertColumnMap J (p n)‖^2=1) :
    ∃ (A:ℕ→H→L[ℂ] H) (hA:∀ n,(A n).adjoint=A n) (hs:∀ n,Summable (fun j=>‖A n (b j)‖^2)),
      (∀ n,(A n).comp (A n)=ensembleOperator (hilbertColumnMap J (p n))) ∧
      (∀ n,(∑' j,‖A n (b j)‖^2)=1) ∧
      ∃ q:ℕ→lp (fun _:κ=>V) 2,
        (∀ n,hilbertColumnMap J (q n)=canonicalColumns b (A n) (hs n)) ∧
        (∀ n,ensembleOperator (q n)=ensembleOperator (p n)) ∧ (∀ n,‖q n‖=‖p n‖) := by
  choose A hA hs hEq hMass q hq hCov hN using fun n=>canonicalGraph_lifting J hJ (p n) b (hm n)
  exact ⟨A,hA,hs,hEq,hMass,q,hq,hCov,hN⟩

#print axioms canonicalGraph_sequence
end GarrigueFull
