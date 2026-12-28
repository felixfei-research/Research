import ASEPActualFreeWeightedParseval
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def negativeFreeAxis {n:ℕ} (i:FreeTupleIndex n):FreeAxisDirection n:=(i,false)
theorem negativeFreeAxisStep {n:ℕ} (i:FreeTupleIndex n):
    freeAxisStep (negativeFreeAxis i)= -(Pi.single i (1:ℤ)):=by
  funext j;by_cases h:j=i
  · subst j;simp [freeAxisStep,negativeFreeAxis,freeAxisSign]
  · simp [freeAxisStep,negativeFreeAxis,freeAxisSign,h]
theorem freeTupleIndexEquiv_shift {n:ℕ} (k:FreeTupleIndex n→ℤ) (p:Fin 2→ℤ):
    freeTupleIndexEquiv n (k+freeDiagonalIndex p)=tupleJointShift p (freeTupleIndexEquiv n k):=by
  funext i
  apply Prod.ext <;> simp [freeTupleIndexEquiv,jointIndexEquiv,freeDiagonalIndex,tupleJointShift,jointShiftSite,horizontalShiftSite,verticalShiftSite,Pi.add_apply]

def freeAxisActualAnchor {n:ℕ} (a:FreeAxisDirection n) (r:FreeAxisRep a):ActualTupleMove n:=
  ⟨(absoluteFreeAxisMove a r.val).val,by
    constructor
    · change freeTupleIndexEquiv n r.val a.1.1=(0,0)
      simp [freeTupleIndexEquiv,jointIndexEquiv,r.property]
    · have h:neighbor (freeTupleIndexEquiv n r.val a.1.1) (absoluteFreeAxisMove a r.val).val.2.2:=
        (absoluteFreeAxisMove a r.val).property
      have hh:freeTupleIndexEquiv n r.val a.1.1=(0,0):=by simp [freeTupleIndexEquiv,jointIndexEquiv,r.property]
      rw [hh] at h
      exact h⟩

theorem freeAxisActualAnchor_shift {n:ℕ} (a:FreeAxisDirection n) (r:FreeAxisRep a) (p:Fin 2→ℤ):
    absoluteFreeAxisMove a (freeAxisBaseShift a r p)=absoluteTupleFromAnchor (freeAxisActualAnchor a r) p:=by
  apply Subtype.ext
  apply Prod.ext
  · exact freeTupleIndexEquiv_shift r.val p
  · apply Prod.ext
    · rfl
    · change freeTupleIndexEquiv n ((r.val+freeDiagonalIndex p)+freeAxisStep a) a.1.1=
        jointShiftSite p (freeTupleIndexEquiv n (r.val+freeAxisStep a) a.1.1)
      rw [show (r.val+freeDiagonalIndex p)+freeAxisStep a=(r.val+freeAxisStep a)+freeDiagonalIndex p by abel,freeTupleIndexEquiv_shift]
      rfl

theorem freeAxisActualAnchor_inj (n:ℕ):
    Function.Injective (fun a:Σ i:FreeTupleIndex n,FreeAxisRep (negativeFreeAxis i)=>freeAxisActualAnchor (negativeFreeAxis a.1) a.2):=by
  rintro ⟨i,r⟩ ⟨j,s⟩ h
  change freeAxisActualAnchor (negativeFreeAxis i) r=freeAxisActualAnchor (negativeFreeAxis j) s at h
  have hh:absoluteFreeAxisMove (negativeFreeAxis i) r.val=absoluteFreeAxisMove (negativeFreeAxis j) s.val:=
    Subtype.ext (congrArg (fun m:ActualTupleMove n=>m.val) h)
  have he:=absoluteFreeAxisMove_injective n (a₁:=(negativeFreeAxis i,r.val)) (a₂:=(negativeFreeAxis j,s.val)) hh
  have hij:i=j:=congrArg (fun a:FreeAxisDirection n×(FreeTupleIndex n→ℤ)=>a.1.1) he
  subst j
  have hrs:r.val=s.val:=congrArg Prod.snd he
  have hsub:r=s:=Subtype.ext hrs
  subst s
  rfl

def freePhysicalAxisDiff {n:ℕ} (i:FreeTupleIndex n) (u:FreeTupleSequence n):FreeTupleSequence n:=
  u-freeTupleShift (Pi.single i 1) u

theorem actualFreeOrbitGradient (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (i:FreeTupleIndex n) (r:FreeAxisRep (negativeFreeAxis i)):
    freeAxisOrbitSeq (negativeFreeAxis i) r (freePhysicalAxisDiff i (actualFreeTupleSeq n g hg))=
      actualTupleMoveLineSeq n hn g hg (freeAxisActualAnchor (negativeFreeAxis i) r):=by
  apply Subtype.ext;funext p
  let a:=negativeFreeAxis i
  let k:=freeAxisBaseShift a r p
  change freePhysicalAxisDiff i (actualFreeTupleSeq n g hg) k=_
  unfold freePhysicalAxisDiff
  rw [lp.coeFn_sub,Pi.sub_apply,freeTupleShift_val,absoluteTupleGradientLine]
  rw [←freeAxisActualAnchor_shift,absoluteFreeAxisMove_after]
  change tupleZeroExtension g (freeTupleIndexEquiv n k)-tupleZeroExtension g (freeTupleIndexEquiv n (k-Pi.single i 1))=
    tupleZeroExtension g (freeTupleIndexEquiv n k)-tupleZeroExtension g (freeTupleIndexEquiv n (k+freeAxisStep a))
  simp only [a,negativeFreeAxisStep,sub_eq_add_neg]

#print axioms freeAxisActualAnchor_inj
#print axioms actualFreeOrbitGradient
end
end ASEPTwoPin
