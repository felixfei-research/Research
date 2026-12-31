import GarrigueHilbertColumnMap

noncomputable section
open scoped InnerProductSpace
namespace GarrigueFull
variable {H V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι κ:Type*}

theorem ensembleColumnMap_covariance_equal (J:V→L[ℂ] H) (p:lp (fun _:ι=>V) 2) (q:lp (fun _:κ=>V) 2)
    (h:ensembleOperator p=ensembleOperator q) :
    ensembleOperator (hilbertColumnMap J p)=ensembleOperator (hilbertColumnMap J q) := by
  apply ContinuousLinearMap.ext
  intro x
  change ensembleOperator (fun i=>J (p i)) x=ensembleOperator (fun j=>J (q j)) x
  calc
    _=J (ensembleOperator p (J.adjoint x)):=ensembleOperator_push_apply J _ (hilbertColumn_summable p) x
    _=J (ensembleOperator q (J.adjoint x)):=congrArg (fun A:V→L[ℂ] V=>J (A (J.adjoint x))) h
    _=_:=(ensembleOperator_push_apply J _ (hilbertColumn_summable q) x).symm

#print axioms ensembleColumnMap_covariance_equal
end GarrigueFull
