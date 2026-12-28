import ASEPActualFreeMassOrbitGeometry
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualFreeAxisAnchoredTuple {n:ℕ} (a:FreeAxisDirection n):
    FreeAxisRep a ≃ {x:Fin n→Site//x a.1.1=(0,0)} where
  toFun r:=⟨freeTupleIndexEquiv n r.val,by simp [freeTupleIndexEquiv,jointIndexEquiv,r.property]⟩
  invFun x:=⟨(freeTupleIndexEquiv n).symm x.val,by intro j;change (jointIndexEquiv.symm (x.val a.1.1)) j=0;rw [x.property];fin_cases j <;> rfl⟩
  left_inv r:=Subtype.ext ((freeTupleIndexEquiv n).symm_apply_apply r.val)
  right_inv x:=Subtype.ext ((freeTupleIndexEquiv n).apply_symm_apply x.val)

theorem actualReferenceCanonicalTupleMass (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hχ:∀p,‖χ p‖=1) (i:Fin n):
    (∑'x:ActualAnchoredInjectiveTuple i,ENNReal.ofReal (‖tupleZeroExtension f x.val‖^2))=actualFiberMass n f:=by
  rw [←(actualCanonicalTupleAnchorEquiv n hn i).tsum_eq]
  have he:∀a:ActualCanonicalTupleOrder n,ENNReal.ofReal (‖tupleZeroExtension f (actualCanonicalTupleAnchorEquiv n hn i a).val‖^2)=
    ENNReal.ofReal (‖tupleZeroExtension f (fun j=>(a.2 j).val)‖^2):=by
    intro a
    let x:Fin n→Site:=fun j=>(a.2 j).val
    let p:Fin 2→ℤ:= -jointIndex (x i).1 (x i).2
    change ENNReal.ofReal (‖tupleZeroExtension f (tupleJointShift p x)‖^2)=_
    rw [tupleZeroExtension_covariant χ f hf,norm_mul,hχ,one_mul]
  simp_rw [he]
  rw [ENNReal.tsum_sigma (f:=fun (A:JointDegreeRep n) (e:Fin n≃{z:Site//z∈A.val.val.val})=>
    ENNReal.ofReal (‖tupleZeroExtension f (fun j=>(e j).val)‖^2))]
  unfold actualFiberMass
  apply tsum_congr;intro A
  rw [tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),tupleZeroExtension_orderMass f _ A.val.property]

def actualAnchoredInjectiveRestrict {n:ℕ} (i:Fin n):
    {x:{x:Fin n→Site//x i=(0,0)}//Function.Injective x.val}≃ActualAnchoredInjectiveTuple i where
  toFun x:=⟨x.val.val,x.property,x.val.property⟩
  invFun x:=⟨⟨x.val,x.property.2⟩,x.property.1⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem actualFreeAxisTupleFiberMass (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hχ:∀p,‖χ p‖=1) (a:FreeAxisDirection n):
    (∑' r:FreeAxisRep a,ENNReal.ofReal (‖tupleZeroExtension f (freeTupleIndexEquiv n r.val)‖^2))=actualFiberMass n f:=by
  classical
  have h:∀r:FreeAxisRep a, (actualFreeAxisAnchoredTuple a r).val=freeTupleIndexEquiv n r.val:=fun _=>rfl
  rw [←show (∑' r:FreeAxisRep a,ENNReal.ofReal (‖tupleZeroExtension f (actualFreeAxisAnchoredTuple a r).val‖^2))=
      (∑' r:FreeAxisRep a,ENNReal.ofReal (‖tupleZeroExtension f (freeTupleIndexEquiv n r.val)‖^2)) by simp_rw [h]]
  rw [(actualFreeAxisAnchoredTuple a).tsum_eq (fun x:{x:Fin n→Site//x a.1.1=(0,0)}=>ENNReal.ofReal (‖tupleZeroExtension f x.val‖^2))]
  let S:Set {x:Fin n→Site//x a.1.1=(0,0)}:={x|Function.Injective x.val}
  have hsupport:Function.support (fun x:{x:Fin n→Site//x a.1.1=(0,0)}=>ENNReal.ofReal (‖tupleZeroExtension f x.val‖^2))⊆S:=by
    intro x hx;by_contra hn
    change ¬Function.Injective x.val at hn
    apply hx
    change ENNReal.ofReal (‖tupleZeroExtension f x.val‖^2)=0
    rw [tupleZeroExtension,if_neg hn];simp
  rw [←tsum_subtype_eq_of_support_subset hsupport]
  change (∑' x:{x:{x:Fin n→Site//x a.1.1=(0,0)}//Function.Injective x.val},ENNReal.ofReal (‖tupleZeroExtension f x.val.val‖^2))=_
  rw [←(actualAnchoredInjectiveRestrict a.1.1).symm.tsum_eq (fun x:{x:{x:Fin n→Site//x a.1.1=(0,0)}//Function.Injective x.val}=>ENNReal.ofReal (‖tupleZeroExtension f x.val.val‖^2))]
  exact actualReferenceCanonicalTupleMass n hn χ f hf hχ a.1.1

#print axioms actualFreeAxisTupleFiberMass
end
end ASEPTwoPin
