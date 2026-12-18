import CDBipFewClass

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

/-- Part I §1, condition 4. The local dimension is the cardinality of a local basis. -/
def PartIDimensionCriterion : Prop :=
  Fintype.card (Active Y) ≤ 1 ∨
    ∃ e : Fin 2 ≃ Active Y,
      (Fintype.card (Retain Y (e 0)) - 1) * (Fintype.card (Retain Y (e 1)) - 1) ≤ 2

private theorem two_active_count (e : Fin 2 ≃ Active Y) : Fintype.card (Active Y)=2 := by
  simpa using (Fintype.card_congr e).symm

private def active_basis (i : Active Y) :
    Retain Y i ≃ Fin ((Fintype.card (Retain Y i)-1)+1) := by
  have h : 2≤Fintype.card (Retain Y i) := i.2
  exact Fintype.equivFinOfCardEq (by omega)

private theorem active_two_number (e f : Fin 2 ≃ Active Y) :
    (Fintype.card (Retain Y (e 0)) - 1) * (Fintype.card (Retain Y (e 1)) - 1) =
    (Fintype.card (Retain Y (f 0)) - 1) * (Fintype.card (Retain Y (f 1)) - 1) := by
  let d := fun i : Active Y => Fintype.card (Retain Y i)-1
  exact (two_prod e d).symm.trans (two_prod f d)

theorem partI_classification
    (h22 : LowDimTransposeSufficiency 1) (h23 : LowDimTransposeSufficiency 2) :
    (HasMultiTraceOneTests Y ↔ PartIDimensionCriterion Y) ∧
    (HasMultiDensityTests Y ↔ PartIDimensionCriterion Y) ∧
    (HasMultiHomogeneousInvariantTests Y ↔ PartIDimensionCriterion Y) := by
  classical
  have forwardCone : PartIDimensionCriterion Y → HasMultiHomogeneousInvariantTests Y := by
    rintro (h|⟨e,he⟩)
    · exact (deleteUnit_invariantCone_iff Y).mpr (few_cone_tests (Retain Y) h)
    · have H := two_site_classification (Retain Y) e (active_basis Y (e 0)) (active_basis Y (e 1)) h22 h23
      exact (deleteUnit_invariantCone_iff Y).mpr (H.2.2.mpr he)
  have necessary : HasMultiDensityTests Y → PartIDimensionCriterion Y := by
    intro hD
    by_cases hf : Fintype.card (Active Y)≤1
    · exact Or.inl hf
    · have hg : ¬3≤Fintype.card (Active Y) := by
        intro h
        exact (multipartite_negative_of_count Y h).2.1 hD
      have hcard : Fintype.card (Active Y)=2 := by omega
      let e : Fin 2 ≃ Active Y := (Fintype.equivFinOfCardEq hcard).symm
      have H := two_site_classification (Retain Y) e (active_basis Y (e 0)) (active_basis Y (e 1)) h22 h23
      exact Or.inr ⟨e,H.2.1.mp ((deleteUnit_density_iff Y).mp hD)⟩
  have forwardTrace (h : PartIDimensionCriterion Y) : HasMultiTraceOneTests Y :=
    multiInvariant_to_traceTests Y (forwardCone h)
  exact ⟨⟨fun h=>necessary (multiTraceOne_tests_to_density Y h),forwardTrace⟩,
    ⟨necessary,fun h=>multiTraceOne_tests_to_density Y (forwardTrace h)⟩,
    ⟨fun h=>necessary (multiTraceOne_tests_to_density Y (multiInvariant_to_traceTests Y h)),forwardCone⟩⟩

#print axioms partI_classification
end CDBipartite
