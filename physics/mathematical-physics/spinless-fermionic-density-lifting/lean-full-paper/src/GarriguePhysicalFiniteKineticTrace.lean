import GarrigueFiniteKineticOperator
import GarriguePhysicalGraphNorm
import GarriguePhysicalTraceReindex
set_option maxHeartbeats 1300000
noncomputable section
open scoped ENNReal
open MeasureTheory Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {κ:Type*}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "V" => (complexFermionGraph (N:=N) (d:=d))
local notation "L" => Lp ℂ 2 (volume:Measure (PhysicalConfig d N))

theorem physical_factor_graph_iff_kinetic {Ω:Set X}
    (b:HilbertBasis κ ℂ L) (A:L→L[ℂ] L) (hs:Summable (fun j=>‖A (b j)‖^2)) :
    finiteGraphFactorTrace (euclideanFermionValueCLM (N:=N) (d:=d) Ω) b A ↔
      ∃ v:κ→V Ω,(∀ j,euclideanFermionValueCLM (N:=N) (d:=d) Ω (v j)=A (b j)) ∧
        Summable (fun j=>physicalKinetic (N:=N) (d:=d) (v j)) := by
  have hN (v:κ→V Ω) (hv:∀ j,euclideanFermionValueCLM (N:=N) (d:=d) Ω (v j)=A (b j)) (j:κ) :
      ‖v j‖^2=‖A (b j)‖^2+physicalKinetic (N:=N) (d:=d) (v j) := by
    rw [←hv j]
    exact physicalGraph_norm_decompose (v j)
  constructor
  · rintro ⟨v,hv,hvS⟩
    refine ⟨v,hv,Summable.of_nonneg_of_le (fun j=>Finset.sum_nonneg fun _ _=>sq_nonneg _) ?_ hvS⟩
    intro j
    rw [hN v hv j]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rintro ⟨v,hv,hK⟩
    exact ⟨v,hv,by simp_rw [hN v hv]; exact hs.add hK⟩

theorem physical_finite_kinetic_trace_equivalence {Ω:Set X}
    (b:HilbertBasis κ ℂ L) (Γ:L→L[ℂ] L) (hTr:positiveTrace b Γ=1)
    (A:L→L[ℂ] L) (hA:A.adjoint=A) (hAA:A.comp A=Γ) :
    (∃ v:κ→V Ω,(∀ j,euclideanFermionValueCLM (N:=N) (d:=d) Ω (v j)=A (b j)) ∧
      Summable (fun j=>physicalKinetic (N:=N) (d:=d) (v j))) ↔
      ∃ p:lp (fun _:κ=>V Ω) 2,Γ=ensembleOperator (physicalGraphColumns (N:=N) (d:=d) p) := by
  have hf:positiveTrace b (A.comp A)≠⊤:=by rw [hAA,hTr]; exact ENNReal.one_ne_top
  have hs:=finiteTrace_factor_summable b A hA hf
  exact (physical_factor_graph_iff_kinetic b A hs).symm.trans
    (finiteGraphFactorTrace_equiv (euclideanFermionValueCLM (N:=N) (d:=d) Ω)
      (euclideanFermionValueCLM_injective Ω) b Γ hTr A hA hAA)

#print axioms physical_factor_graph_iff_kinetic
#print axioms physical_finite_kinetic_trace_equivalence
end GarrigueFull
