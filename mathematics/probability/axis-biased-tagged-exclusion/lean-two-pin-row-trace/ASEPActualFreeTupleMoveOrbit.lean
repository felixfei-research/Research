import ASEPActualFreeTupleOrbit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

abbrev AbsoluteTupleMove (n:ℕ):={m:(Fin n→Site)×Fin n×Site//neighbor (m.1 m.2.1) m.2.2}

def absoluteTupleMoveIndex {n:ℕ} (m:AbsoluteTupleMove n):Fin 2→ℤ:=
  jointIndex (m.val.1 m.val.2.1).1 (m.val.1 m.val.2.1).2

def absoluteTupleAnchor {n:ℕ} (m:AbsoluteTupleMove n):ActualTupleMove n:=by
  let k:=absoluteTupleMoveIndex m
  refine ⟨(tupleJointShift (-k) m.val.1,m.val.2.1,jointShiftSite (-k) m.val.2.2),?_⟩
  constructor
  · change jointShiftSite (-k) (m.val.1 m.val.2.1)=(0,0)
    exact jointMarkedOffset_advance _
  · have h:jointShiftSite (-k) (m.val.1 m.val.2.1)=(0,0):=jointMarkedOffset_advance _
    rw [←h]
    exact (neighbor_jointShift (-k) (m.val.1 m.val.2.1) m.val.2.2).2 m.property

def absoluteTupleFromAnchor {n:ℕ} (m:ActualTupleMove n) (k:Fin 2→ℤ):AbsoluteTupleMove n:=by
  refine ⟨(tupleJointShift k m.val.1,m.val.2.1,jointShiftSite k m.val.2.2),?_⟩
  change neighbor (jointShiftSite k (m.val.1 m.val.2.1)) (jointShiftSite k m.val.2.2)
  rw [m.property.1]
  exact (neighbor_jointShift k (0,0) m.val.2.2).2 m.property.2

theorem absoluteTupleFromAnchor_index {n:ℕ} (m:ActualTupleMove n) (k:Fin 2→ℤ):
    absoluteTupleMoveIndex (absoluteTupleFromAnchor m k)=k:=by
  unfold absoluteTupleMoveIndex
  change jointIndex (jointShiftSite k (m.val.1 m.val.2.1)).1 (jointShiftSite k (m.val.1 m.val.2.1)).2=k
  rw [m.property.1]
  funext i;fin_cases i <;> simp [jointShiftSite,horizontalShiftSite,verticalShiftSite,jointIndex]
theorem absoluteTupleAnchor_left {n:ℕ} (m:AbsoluteTupleMove n):
    absoluteTupleFromAnchor (absoluteTupleAnchor m) (absoluteTupleMoveIndex m)=m:=by
  apply Subtype.ext;apply Prod.ext
  · funext i
    change jointShiftSite (absoluteTupleMoveIndex m) (jointShiftSite (-absoluteTupleMoveIndex m) (m.val.1 i))=m.val.1 i
    rw [jointShiftSite_add,neg_add_cancel,jointShiftSite_zero]
  · apply Prod.ext
    · rfl
    · change jointShiftSite (absoluteTupleMoveIndex m) (jointShiftSite (-absoluteTupleMoveIndex m) m.val.2.2)=m.val.2.2
      rw [jointShiftSite_add,neg_add_cancel,jointShiftSite_zero]
theorem absoluteTupleAnchor_right {n:ℕ} (m:ActualTupleMove n) (k:Fin 2→ℤ):
    absoluteTupleAnchor (absoluteTupleFromAnchor m k)=m:=by
  apply Subtype.ext;apply Prod.ext
  · funext i
    change jointShiftSite (-absoluteTupleMoveIndex (absoluteTupleFromAnchor m k)) (jointShiftSite k (m.val.1 i))=m.val.1 i
    rw [absoluteTupleFromAnchor_index,jointShiftSite_add,add_neg_cancel,jointShiftSite_zero]
  · apply Prod.ext
    · rfl
    · change jointShiftSite (-absoluteTupleMoveIndex (absoluteTupleFromAnchor m k)) (jointShiftSite k m.val.2.2)=m.val.2.2
      rw [absoluteTupleFromAnchor_index,jointShiftSite_add,add_neg_cancel,jointShiftSite_zero]
def absoluteTupleMoveEquiv (n:ℕ):AbsoluteTupleMove n≃ActualTupleMove n×(Fin 2→ℤ):=
  ⟨fun m=>(absoluteTupleAnchor m,absoluteTupleMoveIndex m),fun a=>absoluteTupleFromAnchor a.1 a.2,
   absoluteTupleAnchor_left,fun a=>Prod.ext (absoluteTupleAnchor_right a.1 a.2) (absoluteTupleFromAnchor_index a.1 a.2)⟩

def absoluteTupleAfter {n:ℕ} (m:AbsoluteTupleMove n):Fin n→Site:=Function.update m.val.1 m.val.2.1 m.val.2.2

theorem absoluteTupleFromAnchor_after {n:ℕ} (m:ActualTupleMove n) (k:Fin 2→ℤ):
    absoluteTupleAfter (absoluteTupleFromAnchor m k)=tupleJointShift k (tupleMoveAfter m):=by
  funext i
  by_cases h:i=m.val.2.1
  · subst i
    change Function.update (tupleJointShift k m.val.1) m.val.2.1 (jointShiftSite k m.val.2.2) m.val.2.1 = jointShiftSite k (Function.update m.val.1 m.val.2.1 m.val.2.2 m.val.2.1)
    rw [Function.update_self,Function.update_self]
  · unfold absoluteTupleAfter tupleMoveAfter
    change Function.update (tupleJointShift k m.val.1) m.val.2.1 (jointShiftSite k m.val.2.2) i=
       jointShiftSite k (Function.update m.val.1 m.val.2.1 m.val.2.2 i)
    rw [Function.update_of_ne h,Function.update_of_ne h]
    rfl

theorem absoluteTupleGradientLine (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (m:ActualTupleMove n) (k:Fin 2→ℤ):
    actualTupleMoveLineSeq n hn g hg m k=
      tupleZeroExtension g (absoluteTupleFromAnchor m k).val.1-
        tupleZeroExtension g (absoluteTupleAfter (absoluteTupleFromAnchor m k)):=by
  unfold actualTupleMoveLineSeq
  rw [lp.coeFn_sub,Pi.sub_apply,actualTupleLineSeq_val,actualTupleLineSeq_val,absoluteTupleFromAnchor_after]
  rfl
#print axioms absoluteTupleMoveEquiv
#print axioms absoluteTupleGradientLine
end
end ASEPTwoPin
