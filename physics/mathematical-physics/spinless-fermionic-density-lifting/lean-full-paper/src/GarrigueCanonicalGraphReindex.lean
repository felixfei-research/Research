import GarrigueCanonicalGraphLifting
import GarrigueEnsemblePushEqual
set_option maxHeartbeats 1000000
noncomputable section
namespace GarrigueFull
variable {H V:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι κ:Type*}
theorem canonicalGraph_reindex (J:V→L[ℂ] H) (hJ:Function.Injective J)
    (p:lp (fun _:ι=>V) 2) (b:HilbertBasis κ ℂ H) (hm:‖hilbertColumnMap J p‖^2=1) :
    ∃ q:lp (fun _:κ=>V) 2,ensembleOperator q=ensembleOperator p ∧
      ensembleOperator (hilbertColumnMap J q)=ensembleOperator (hilbertColumnMap J p) := by
  obtain ⟨A,hA,hs,hEq,hMass,q,hq,hCov,hN⟩:=canonicalGraph_lifting J hJ p b hm
  exact ⟨q,hCov,ensembleColumnMap_covariance_equal J q p hCov⟩
#print axioms canonicalGraph_reindex
end GarrigueFull
