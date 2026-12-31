import GarrigueCanonicalGraphLifting
import GarrigueEnsemblePushEqual
set_option maxHeartbeats 1200000
noncomputable section
open scoped ENNReal
namespace GarrigueFull
variable {H V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι κ:Type*}
def finiteGraphFactorTrace (J:V→L[ℂ] H) (b:HilbertBasis κ ℂ H) (A:H→L[ℂ] H) : Prop :=
  ∃ v:κ→V,(∀ j,J (v j)=A (b j)) ∧ Summable (fun j=>‖v j‖^2)

theorem finiteGraphFactorTrace_equiv (J:V→L[ℂ] H) (hJ:Function.Injective J)
    (b:HilbertBasis κ ℂ H) (Γ:H→L[ℂ] H) (hTr:positiveTrace b Γ=1)
    (A:H→L[ℂ] H) (hA:A.adjoint=A) (hAA:A.comp A=Γ) :
    finiteGraphFactorTrace J b A ↔ ∃ p:lp (fun _:κ=>V) 2,Γ=ensembleOperator (hilbertColumnMap J p) := by
  have hf:positiveTrace b (A.comp A)≠⊤:=by rw [hAA,hTr]; exact ENNReal.one_ne_top
  have hs:=finiteTrace_factor_summable b A hA hf
  have he:=ensembleOperator_of_selfAdjoint_factor b A hA hf
  constructor
  · rintro ⟨v,hv,hvS⟩
    let p:=hilbertColumns v hvS
    refine ⟨p,?_⟩
    rw [←hAA,←he]
    congr 1
    funext j
    exact (hv j).symm
  · rintro ⟨p,hp⟩
    have hCov:ensembleOperator (fun j=>J (p j))=ensembleOperator (fun j=>A (b j)):=hp.symm.trans (hAA.symm.trans he.symm)
    obtain ⟨s,c,_⟩:=exists_hilbertBasis ℂ V
    obtain ⟨v,hv,hvS,_⟩:=ensemble_lift_to_same_covariance J hJ p (hilbertColumn_summable p) (fun j=>A (b j)) hs hCov c
    exact ⟨v,hv,hvS⟩

theorem finiteGraphFactorTrace_all_indices (J:V→L[ℂ] H) (hJ:Function.Injective J)
    (b:HilbertBasis κ ℂ H) (Γ:H→L[ℂ] H) (hTr:positiveTrace b Γ=1)
    (A:H→L[ℂ] H) (hA:A.adjoint=A) (hAA:A.comp A=Γ)
    (p:lp (fun _:ι=>V) 2) (hp:Γ=ensembleOperator (hilbertColumnMap J p)) :
    finiteGraphFactorTrace J b A := by
  have hf:positiveTrace b (A.comp A)≠⊤:=by rw [hAA,hTr]; exact ENNReal.one_ne_top
  have hs:=finiteTrace_factor_summable b A hA hf
  have he:=ensembleOperator_of_selfAdjoint_factor b A hA hf
  have hCov:ensembleOperator (fun j=>J (p j))=ensembleOperator (fun j=>A (b j)):=hp.symm.trans (hAA.symm.trans he.symm)
  obtain ⟨s,c,_⟩:=exists_hilbertBasis ℂ V
  obtain ⟨v,hv,hvS,_⟩:=ensemble_lift_to_same_covariance J hJ p (hilbertColumn_summable p) (fun j=>A (b j)) hs hCov c
  exact ⟨v,hv,hvS⟩

#print axioms finiteGraphFactorTrace_equiv
#print axioms finiteGraphFactorTrace_all_indices
end GarrigueFull
