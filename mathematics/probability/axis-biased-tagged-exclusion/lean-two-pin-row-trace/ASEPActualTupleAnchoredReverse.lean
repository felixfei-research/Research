import ASEPActualTupleMove
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def tupleJointShift {n:ℕ} (k:Fin 2→ℤ) (x:Fin n→Site):Fin n→Site:=fun i=>jointShiftSite k (x i)

theorem tupleJointShift_inj_iff {n:ℕ} (k:Fin 2→ℤ) (x:Fin n→Site):
    Function.Injective (tupleJointShift k x)↔Function.Injective x:=by
  constructor
  · intro h i j he;apply h;change jointShiftSite k (x i)=jointShiftSite k (x j);rw [he]
  · intro h i j he;exact h (jointShiftSite_inj k he)

theorem tupleCloud_jointShift {n:ℕ} (k:Fin 2→ℤ) (x:Fin n→Site):
    tupleCloud (tupleJointShift k x)=jointShiftCloud k (tupleCloud x):=by
  ext z
  rw [tupleCloud_mem,jointShiftCloud_mem]
  constructor
  · rintro ⟨i,rfl⟩;exact ⟨x i,(tupleCloud_mem _ _).2 ⟨i,rfl⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩;obtain ⟨i,rfl⟩:=(tupleCloud_mem _ _).1 hq;exact ⟨i,rfl⟩

theorem tupleZeroExtension_covariant {n:ℕ} (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (k:Fin 2→ℤ) (x:Fin n→Site):
    tupleZeroExtension f (tupleJointShift k x)=χ k*tupleZeroExtension f x:=by
  classical
  unfold tupleZeroExtension
  by_cases h:Function.Injective x
  · rw [if_pos h,if_pos ((tupleJointShift_inj_iff k x).2 h),tupleCloud_jointShift,hf,mul_div_assoc]
  · rw [if_neg h,if_neg (fun hh=>h ((tupleJointShift_inj_iff k x).1 hh)),mul_zero]

abbrev ActualTupleMove (n:ℕ):={m:(Fin n→Site)×Fin n×Site//m.1 m.2.1=(0,0)∧neighbor (0,0) m.2.2}

def tupleMoveOffset {n:ℕ} (m:ActualTupleMove n):Fin 2→ℤ:=jointIndex m.val.2.2.1 m.val.2.2.2

def tupleMoveAfter {n:ℕ} (m:ActualTupleMove n):Fin n→Site:=Function.update m.val.1 m.val.2.1 m.val.2.2

def tupleReverseTarget {n:ℕ} (m:ActualTupleMove n):Site:=jointShiftSite (-tupleMoveOffset m) (0,0)

def actualTupleMoveReverse {n:ℕ} (m:ActualTupleMove n):ActualTupleMove n:=by
  refine ⟨(tupleJointShift (-tupleMoveOffset m) (tupleMoveAfter m),m.val.2.1,tupleReverseTarget m),?_⟩
  constructor
  · change jointShiftSite (-tupleMoveOffset m) (tupleMoveAfter m m.val.2.1)=(0,0)
    unfold tupleMoveAfter tupleMoveOffset
    rw [Function.update_self]
    exact jointMarkedOffset_advance _
  · have h:= (neighbor_jointShift (-tupleMoveOffset m) (0,0) m.val.2.2).2 m.property.2
    have h0:jointShiftSite (-tupleMoveOffset m) m.val.2.2=(0,0):=jointMarkedOffset_advance _
    rw [h0] at h
    exact (neighbor_symm _ _).mp h

theorem tupleReverse_offset {n:ℕ} (m:ActualTupleMove n):
    tupleMoveOffset (actualTupleMoveReverse m)= -tupleMoveOffset m:=by
  funext i;fin_cases i <;> simp [tupleMoveOffset,actualTupleMoveReverse,tupleReverseTarget,jointShiftSite,horizontalShiftSite,verticalShiftSite,jointIndex]

theorem tupleReverse_after {n:ℕ} (m:ActualTupleMove n):
    tupleMoveAfter (actualTupleMoveReverse m)=tupleJointShift (-tupleMoveOffset m) m.val.1:=by
  funext i
  by_cases hi:i=m.val.2.1
  · subst i
    change Function.update (tupleJointShift (-tupleMoveOffset m) (tupleMoveAfter m)) m.val.2.1 (tupleReverseTarget m) m.val.2.1 =
      jointShiftSite (-tupleMoveOffset m) (m.val.1 m.val.2.1)
    rw [Function.update_self,m.property.1]
    rfl
  · change Function.update (tupleJointShift (-tupleMoveOffset m) (tupleMoveAfter m)) m.val.2.1 (tupleReverseTarget m) i =
      jointShiftSite (-tupleMoveOffset m) (m.val.1 i)
    rw [Function.update_of_ne hi]
    change jointShiftSite (-tupleMoveOffset m) (Function.update m.val.1 m.val.2.1 m.val.2.2 i)=_
    rw [Function.update_of_ne hi]

theorem actualTupleMoveReverse_inv {n:ℕ} (m:ActualTupleMove n):
    actualTupleMoveReverse (actualTupleMoveReverse m)=m:=by
  apply Subtype.ext
  apply Prod.ext
  · change tupleJointShift (-tupleMoveOffset (actualTupleMoveReverse m)) (tupleMoveAfter (actualTupleMoveReverse m))=m.val.1
    rw [tupleReverse_offset,neg_neg,tupleReverse_after]
    funext i
    change jointShiftSite (tupleMoveOffset m) (jointShiftSite (-tupleMoveOffset m) (m.val.1 i))=_
    rw [jointShiftSite_add,neg_add_cancel,jointShiftSite_zero]
  · apply Prod.ext
    · rfl
    · change jointShiftSite (-tupleMoveOffset (actualTupleMoveReverse m)) (0,0)=m.val.2.2
      rw [tupleReverse_offset,neg_neg]
      simp [tupleMoveOffset,jointShiftSite,verticalShiftSite,horizontalShiftSite,jointIndex]

def actualTupleMoveReverseEquiv (n:ℕ):ActualTupleMove n≃ActualTupleMove n:=
  ⟨actualTupleMoveReverse,actualTupleMoveReverse,actualTupleMoveReverse_inv,actualTupleMoveReverse_inv⟩

def actualTupleMoveMass {n:ℕ} (f:Finset Site→ℂ) (m:ActualTupleMove n):ℝ≥0∞:=
  ENNReal.ofReal (‖tupleZeroExtension f m.val.1-tupleZeroExtension f (tupleMoveAfter m)‖^2)

theorem actualTupleMoveMass_reverse {n:ℕ} (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1) (m:ActualTupleMove n):
    actualTupleMoveMass f (actualTupleMoveReverse m)=actualTupleMoveMass f m:=by
  unfold actualTupleMoveMass
  rw [tupleReverse_after]
  change ENNReal.ofReal (‖tupleZeroExtension f (tupleJointShift (-tupleMoveOffset m) (tupleMoveAfter m))-
      tupleZeroExtension f (tupleJointShift (-tupleMoveOffset m) m.val.1)‖^2)=_
  rw [tupleZeroExtension_covariant χ f hf,tupleZeroExtension_covariant χ f hf,←mul_sub,norm_mul,hc,one_mul,norm_sub_rev]

#print axioms actualTupleMoveReverse_inv
#print axioms actualTupleMoveMass_reverse
end
end ASEPTwoPin
