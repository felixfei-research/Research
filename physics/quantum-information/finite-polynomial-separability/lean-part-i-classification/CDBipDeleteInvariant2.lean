import CDBipDeleteConjugation

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

def multiLocalInvariant (p : MultiPoly Y) : Prop :=
  ∀ U : LocalOps Y, LocalUnitary Y U → ∀ A : MultiMat Y,
    MvPolynomial.eval (multiEntryCoord24 (multiAction Y U A)) p =
      MvPolynomial.eval (multiEntryCoord24 A) p

def HasMultiHomogeneousInvariantTests : Prop :=
  ∃ S : Finset (MultiPoly Y), (∀ p∈S, (∃ d,p.IsHomogeneous d) ∧ multiLocalInvariant Y p) ∧
    ∀ A : MultiMat Y, A.IsHermitian →
      (A∈coneOfMultiSep Y ↔ ∀ p∈S,0≤MvPolynomial.eval (multiEntryCoord24 A) p)

def extendOps (U : LocalOps (Retain Y)) : LocalOps Y := addUnitMatrixLocal Y U

theorem restrictOps_unitary (U : LocalOps Y) (h : LocalUnitary Y U) :
    LocalUnitary (Retain Y) (restrictOps Y U) :=
  fun i=>h i.1

theorem extendOps_unitary (U : LocalOps (Retain Y)) (h : LocalUnitary (Retain Y) U) :
    LocalUnitary Y (extendOps Y U) := addUnitMatrixLocal_unitary Y U h

theorem restrictOps_extendOps (U : LocalOps (Retain Y)) :
    restrictOps Y (extendOps Y U) = U := by
  funext i
  simp [restrictOps,extendOps,addUnitMatrixLocal,i.2]

theorem addUnit_action (U : LocalOps (Retain Y)) (h : LocalUnitary (Retain Y) U)
    (A : MultiMat (Retain Y)) :
    addUnitMatrix Y (multiAction (Retain Y) U A) =
      multiAction Y (extendOps Y U) (addUnitMatrix Y A) := by
  have eq := deleteUnit_conjugation Y (extendOps Y U) (extendOps_unitary Y U h) (addUnitMatrix Y A)
  rw [restrictOps_extendOps,delete_add_unit] at eq
  have eq' := congrArg (addUnitMatrix Y) eq
  simpa only [add_delete_unit] using eq'.symm

theorem deleteUnit_rename_invariant {p : MultiPoly (Retain Y)}
    (h : multiLocalInvariant (Retain Y) p) :
    multiLocalInvariant Y (MvPolynomial.rename (deleteUnitCoord Y) p) := by
  intro U hU A
  rw [eval_deleteUnit_rename,eval_deleteUnit_rename,deleteUnit_conjugation Y U hU A]
  exact h (restrictOps Y U) (restrictOps_unitary Y U hU) (deleteUnitMatrix Y A)

theorem addUnit_rename_invariant {p : MultiPoly Y}
    (h : multiLocalInvariant Y p) :
    multiLocalInvariant (Retain Y) (MvPolynomial.rename (addUnitCoord Y) p) := by
  intro U hU A
  rw [eval_addUnit_rename,eval_addUnit_rename,addUnit_action Y U hU A]
  exact h (extendOps Y U) (extendOps_unitary Y U hU) (addUnitMatrix Y A)

theorem deleteUnit_homogeneousInvariant_forward
    (h : HasMultiHomogeneousInvariantTests (Retain Y)) : HasMultiHomogeneousInvariantTests Y := by
  classical
  obtain ⟨S,hI,hS⟩ := h
  refine ⟨S.image (MvPolynomial.rename (deleteUnitCoord Y)),?_ ,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨d,hd⟩,hInv⟩ := hI q hq
    exact ⟨⟨d,hd.rename_isHomogeneous⟩,deleteUnit_rename_invariant Y hInv⟩
  · intro A hA
    rw [←deleteUnit_cone_iff Y A,hS (deleteUnitMatrix Y A) (deleteUnit_hermitian Y hA)]
    constructor
    · intro h p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      rw [eval_deleteUnit_rename]
      exact h q hq
    · intro h p hp
      rw [←eval_deleteUnit_rename]
      exact h _ (Finset.mem_image_of_mem _ hp)

theorem deleteUnit_homogeneousInvariant_backward
    (h : HasMultiHomogeneousInvariantTests Y) : HasMultiHomogeneousInvariantTests (Retain Y) := by
  classical
  obtain ⟨S,hI,hS⟩ := h
  refine ⟨S.image (MvPolynomial.rename (addUnitCoord Y)),?_ ,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨d,hd⟩,hInv⟩ := hI q hq
    exact ⟨⟨d,hd.rename_isHomogeneous⟩,addUnit_rename_invariant Y hInv⟩
  · intro A hA
    have hEq : A∈coneOfMultiSep (Retain Y) ↔ addUnitMatrix Y A∈coneOfMultiSep Y := by
      simpa using deleteUnit_cone_iff Y (addUnitMatrix Y A)
    rw [hEq,hS (addUnitMatrix Y A) (addUnit_hermitian Y hA)]
    constructor
    · intro h p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      rw [eval_addUnit_rename]
      exact h q hq
    · intro h p hp
      rw [←eval_addUnit_rename]
      exact h _ (Finset.mem_image_of_mem _ hp)

theorem deleteUnit_invariantCone_iff :
    HasMultiHomogeneousInvariantTests Y ↔ HasMultiHomogeneousInvariantTests (Retain Y) :=
  ⟨deleteUnit_homogeneousInvariant_backward Y,deleteUnit_homogeneousInvariant_forward Y⟩

#print axioms deleteUnit_traceOne_iff
#print axioms deleteUnit_density_iff
#print axioms deleteUnit_invariantCone_iff
end CDBipartite
