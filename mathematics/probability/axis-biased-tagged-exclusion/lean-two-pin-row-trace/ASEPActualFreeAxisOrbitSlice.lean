import ASEPActualFreeDirectedIntegral
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

abbrev FreeAxisRep {n:ℕ} (a:FreeAxisDirection n):={k:FreeTupleIndex n→ℤ//∀ j:Fin 2,k (a.1.1,j)=0}
def freeAxisBaseShift {n:ℕ} (a:FreeAxisDirection n) (r:FreeAxisRep a) (p:Fin 2→ℤ):FreeTupleIndex n→ℤ:=
  r.val+freeDiagonalIndex p
theorem freeAxisBaseShift_inj {n:ℕ} (a:FreeAxisDirection n) (r:FreeAxisRep a):
    Function.Injective (freeAxisBaseShift a r):=by
  intro p q h;funext j
  have he:=congrFun h (a.1.1,j)
  simpa [freeAxisBaseShift,freeDiagonalIndex,r.property] using he

def freeAxisOrbitEquiv {n:ℕ} (a:FreeAxisDirection n):(FreeAxisRep a×(Fin 2→ℤ))≃(FreeTupleIndex n→ℤ):=by
  refine ⟨fun b=>freeAxisBaseShift a b.1 b.2,fun k=> (⟨k-freeDiagonalIndex (fun j=>k (a.1.1,j)),by intro j;simp [freeDiagonalIndex]⟩,fun j=>k (a.1.1,j)),?_,?_⟩
  · rintro ⟨r,p⟩;apply Prod.ext
    · apply Subtype.ext;funext ij
      simp [freeAxisBaseShift,freeDiagonalIndex,r.property]
    · funext j;simp [freeAxisBaseShift,freeDiagonalIndex,r.property]
  · intro k;funext ij;simp [freeAxisBaseShift,freeDiagonalIndex]

def freeAxisOrbitSeq {n:ℕ} (a:FreeAxisDirection n) (r:FreeAxisRep a) (u:FreeTupleSequence n):JointOrbitSeq:=
  ⟨fun p=>u (freeAxisBaseShift a r p),memℓp_gen (by
    have hs:Summable fun k:FreeTupleIndex n→ℤ=>‖u k‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
    simpa [Function.comp_def] using hs.comp_injective (freeAxisBaseShift_inj a r))⟩

theorem freeAxisOrbitNormSum {n:ℕ} (a:FreeAxisDirection n) (u:FreeTupleSequence n):
    (∑' r:FreeAxisRep a,∑' p:Fin 2→ℤ,ENNReal.ofReal (‖freeAxisOrbitSeq a r u p‖^2))=
       ∑' k:FreeTupleIndex n→ℤ,ENNReal.ofReal (‖u k‖^2):=by
  rw [←ENNReal.tsum_prod (f:=fun (r:FreeAxisRep a) (p:Fin 2→ℤ)=>ENNReal.ofReal (‖freeAxisOrbitSeq a r u p‖^2))]
  exact (freeAxisOrbitEquiv a).tsum_eq (fun k=>ENNReal.ofReal (‖u k‖^2))

theorem freeAxisOrbitShift {n:ℕ} (a:FreeAxisDirection n) (r:FreeAxisRep a) (u:FreeTupleSequence n)
    (p:Fin 2→ℤ):
    freeAxisOrbitSeq a r (freeTupleShift (freeDiagonalIndex p) u)=actualJointShift p (freeAxisOrbitSeq a r u):=by
  apply Subtype.ext;funext q
  change freeTupleShift (freeDiagonalIndex p) u (freeAxisBaseShift a r q)=actualJointShift p (freeAxisOrbitSeq a r u) q
  rw [freeTupleShift_val,actualJointShift_val]
  change u (freeAxisBaseShift a r q-freeDiagonalIndex p)=u (freeAxisBaseShift a r (q-p))
  apply congrArg (fun k:FreeTupleIndex n→ℤ=>u k);funext ij;simp [freeAxisBaseShift,freeDiagonalIndex,sub_eq_add_neg,add_assoc]

#print axioms freeAxisOrbitEquiv
#print axioms freeAxisOrbitNormSum
#print axioms freeAxisOrbitShift
end
end ASEPTwoPin
