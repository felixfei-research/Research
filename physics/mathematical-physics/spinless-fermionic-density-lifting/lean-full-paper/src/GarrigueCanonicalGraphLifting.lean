import GarriguePhysicalColumnDensity
import GarrigueCanonicalColumnsCompactness

set_option maxHeartbeats 2500000
noncomputable section
open scoped InnerProductSpace ENNReal
namespace GarrigueFull
variable {H V:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι κ:Type*}

theorem canonicalGraph_lifting (J:V→L[ℂ] H) (hJ:Function.Injective J)
    (p:lp (fun _:ι=>V) 2) (b:HilbertBasis κ ℂ H) (hm:‖hilbertColumnMap J p‖^2=1) :
    ∃ (A:H→L[ℂ] H) (hA:A.adjoint=A) (hs:Summable (fun j=>‖A (b j)‖^2)),
      (A.comp A=ensembleOperator (hilbertColumnMap J p)) ∧ (∑' j,‖A (b j)‖^2)=1 ∧
      ∃ q:lp (fun _:κ=>V) 2,
        hilbertColumnMap J q=canonicalColumns b A hs ∧
        ensembleOperator q=ensembleOperator p ∧ ‖q‖=‖p‖ := by
  let a:=hilbertColumnMap J p
  have hTr:positiveTrace b (ensembleOperator a)=1 := by
    rw [ensembleOperator_trace b a (hilbertColumn_summable a),←hilbertColumn_norm_sq,show ‖a‖^2=1 from hm]
    simp
  obtain ⟨A,hA,hEq,hs,hMass,he⟩:=positiveTrace_one_ensemble b (ensembleOperator a) (ensembleOperator_positive a (hilbertColumn_summable a)) hTr
  obtain ⟨t,c,_⟩:=exists_hilbertBasis ℂ V
  have hc:ensembleOperator (fun i=>J (p i))=ensembleOperator (fun j=>A (b j)) := he.symm
  obtain ⟨v,hv,hvs,hCov⟩:=ensemble_lift_to_same_covariance J hJ p (hilbertColumn_summable p) (fun j=>A (b j)) hs hc c
  let q:=hilbertColumns v hvs
  have hNorm:‖q‖=‖p‖ := by
    have h := ensembleOperator_boundedProbe_equal v p hvs (hilbertColumn_summable p) hCov (ContinuousLinearMap.id ℂ V) c
    have he:‖q‖^2=‖p‖^2 := by
      rw [hilbertColumn_norm_sq,hilbertColumn_norm_sq]
      exact h
    nlinarith only [he,norm_nonneg q,norm_nonneg p]
  refine ⟨A,hA,hs,hEq,hMass,q,?_,hCov,hNorm⟩
  apply lp.ext
  funext j
  exact hv j

#print axioms canonicalGraph_lifting
end GarrigueFull
