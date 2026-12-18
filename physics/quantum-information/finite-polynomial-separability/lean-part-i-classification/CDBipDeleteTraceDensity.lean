import CDBipDeleteUnit
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite
set_option maxHeartbeats 3500000
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

def deleteUnitCoord (i : MultipartiteEntryIndex24 (MultiIndex (Retain Y))) :
    MultipartiteEntryIndex24 (MultiIndex Y) :=
  (i.1,((deleteUnitIndex Y).symm i.2.1,(deleteUnitIndex Y).symm i.2.2))

def addUnitCoord (i : MultipartiteEntryIndex24 (MultiIndex Y)) :
    MultipartiteEntryIndex24 (MultiIndex (Retain Y)) :=
  (i.1,(deleteUnitIndex Y i.2.1,deleteUnitIndex Y i.2.2))

theorem eval_deleteUnit_rename (M : MultiMat Y) (p : MultiPoly (Retain Y)) :
    MvPolynomial.eval (multiEntryCoord24 M) (MvPolynomial.rename (deleteUnitCoord Y) p) =
      MvPolynomial.eval (multiEntryCoord24 (deleteUnitMatrix Y M)) p := by
  rw [MvPolynomial.eval_rename]; rfl

theorem eval_addUnit_rename (M : MultiMat (Retain Y)) (p : MultiPoly Y) :
    MvPolynomial.eval (multiEntryCoord24 M) (MvPolynomial.rename (addUnitCoord Y) p) =
      MvPolynomial.eval (multiEntryCoord24 (addUnitMatrix Y M)) p := by
  rw [MvPolynomial.eval_rename]; rfl

private theorem trace_subequiv {I J : Type*} (fi : Fintype I) (fj : Fintype J)
    (e : J≃I) (A : Matrix I I ℂ) :
    @Matrix.trace J ℂ fj _ (A.submatrix e e) = @Matrix.trace I ℂ fi _ A := by
  letI : Fintype I := fi
  letI : Fintype J := fj
  exact Equiv.sum_comp e (fun i=>A i i)

theorem deleteUnit_trace (M : MultiMat Y) (fi : Fintype (MultiIndex Y))
    (fj : Fintype (MultiIndex (Retain Y))) :
    @Matrix.trace _ ℂ fj _ (deleteUnitMatrix Y M) = @Matrix.trace _ ℂ fi _ M :=
  trace_subequiv fi fj (deleteUnitIndex Y).symm M

theorem addUnit_trace (M : MultiMat (Retain Y)) (fi : Fintype (MultiIndex (Retain Y))) (fj : Fintype (MultiIndex Y)) :
    @Matrix.trace _ ℂ fj _ (addUnitMatrix Y M) = @Matrix.trace _ ℂ fi _ M :=
  trace_subequiv fi fj (deleteUnitIndex Y) M

theorem deleteUnit_hermitian {M : MultiMat Y} (h : M.IsHermitian) :
    (deleteUnitMatrix Y M).IsHermitian := h.submatrix _

theorem addUnit_hermitian {M : MultiMat (Retain Y)} (h : M.IsHermitian) :
    (addUnitMatrix Y M).IsHermitian := h.submatrix _

theorem deleteUnit_traceOne_forward (h : HasMultiTraceOneTests (Retain Y)) : HasMultiTraceOneTests Y := by
  classical
  obtain ⟨S,hS⟩ := h
  refine ⟨S.image (MvPolynomial.rename (deleteUnitCoord Y)),?_⟩
  intro A hA ht
  rw [←deleteUnit_normalized_iff Y A,hS (deleteUnitMatrix Y A) (deleteUnit_hermitian Y hA) ((deleteUnit_trace Y A _ _).trans ht)]
  constructor
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [eval_deleteUnit_rename]
    exact h q hq
  · intro h p hp
    rw [←eval_deleteUnit_rename]
    exact h _ (Finset.mem_image_of_mem _ hp)

theorem deleteUnit_traceOne_backward (h : HasMultiTraceOneTests Y) : HasMultiTraceOneTests (Retain Y) := by
  classical
  obtain ⟨S,hS⟩ := h
  refine ⟨S.image (MvPolynomial.rename (addUnitCoord Y)),?_⟩
  intro A hA ht
  have hEq : A∈multiSep (Retain Y) ↔ addUnitMatrix Y A∈multiSep Y := by
    simpa using deleteUnit_normalized_iff Y (addUnitMatrix Y A)
  rw [hEq,hS (addUnitMatrix Y A) (addUnit_hermitian Y hA) ((addUnit_trace Y A _ _).trans ht)]
  constructor
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [eval_addUnit_rename]
    exact h q hq
  · intro h p hp
    rw [←eval_addUnit_rename]
    exact h _ (Finset.mem_image_of_mem _ hp)

theorem deleteUnit_traceOne_iff : HasMultiTraceOneTests Y ↔ HasMultiTraceOneTests (Retain Y) :=
  ⟨deleteUnit_traceOne_backward Y,deleteUnit_traceOne_forward Y⟩

private theorem density_subequiv {I J : Type*} (fi : Fintype I) (fj : Fintype J)
    (e : J≃I) (A : Matrix I I ℂ) (h : @density I fi A) :
    @density J fj (A.submatrix e e) := by
  letI : Fintype I := fi
  letI : Fintype J := fj
  exact ⟨h.1.submatrix e,(trace_subequiv fi fj e A).trans h.2⟩

theorem deleteUnit_density_forward (h : HasMultiDensityTests (Retain Y)) : HasMultiDensityTests Y := by
  classical
  obtain ⟨S,hS⟩ := h
  refine ⟨S.image (MvPolynomial.rename (deleteUnitCoord Y)),?_⟩
  intro A hA
  have hs := hS (deleteUnitMatrix Y A) (density_subequiv _ _ (deleteUnitIndex Y).symm A hA)
  rw [←deleteUnit_normalized_iff Y A,hs]
  constructor
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [eval_deleteUnit_rename]
    exact h q hq
  · intro h p hp
    rw [←eval_deleteUnit_rename]
    exact h _ (Finset.mem_image_of_mem _ hp)

theorem deleteUnit_density_backward (h : HasMultiDensityTests Y) : HasMultiDensityTests (Retain Y) := by
  classical
  obtain ⟨S,hS⟩ := h
  refine ⟨S.image (MvPolynomial.rename (addUnitCoord Y)),?_⟩
  intro A hA
  have hEq : A∈multiSep (Retain Y) ↔ addUnitMatrix Y A∈multiSep Y := by
    simpa using deleteUnit_normalized_iff Y (addUnitMatrix Y A)
  have hs := hS (addUnitMatrix Y A) (density_subequiv _ _ (deleteUnitIndex Y) A hA)
  rw [hEq,hs]
  constructor
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [eval_addUnit_rename]
    exact h q hq
  · intro h p hp
    rw [←eval_addUnit_rename]
    exact h _ (Finset.mem_image_of_mem _ hp)

theorem deleteUnit_density_iff : HasMultiDensityTests Y ↔ HasMultiDensityTests (Retain Y) :=
  ⟨deleteUnit_density_backward Y,deleteUnit_density_forward Y⟩

#print axioms deleteUnit_traceOne_iff
#print axioms deleteUnit_density_iff
end CDBipartite
