import ASEPActualTupleSourceEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem tupleAnchoredNeighbor_nonzero (y:Site) (hy:neighbor (0,0) y):y≠(0,0):=by
  intro h;subst y;norm_num [neighbor] at hy

def tupleMarkedCloudRealMass {n:ℕ} (f:Finset Site→ℂ) (E:ActualTupleMarkedCloud n):ℝ:=
  if E.val.val.1.2∈E.val.val.2 then ‖f E.val.val.2‖^2 else
    ‖f E.val.val.2-f (swapSet (0,0) E.val.val.1.2 E.val.val.2)‖^2

theorem tupleMarkedCloudRealMass_nonneg {n:ℕ} (f:Finset Site→ℂ) (E:ActualTupleMarkedCloud n):
    0≤tupleMarkedCloudRealMass f E:=by unfold tupleMarkedCloudRealMass;split_ifs <;> positivity

theorem tupleSourceOrderedMass {n:ℕ} (f:Finset Site→ℂ) (E:ActualTupleMarkedCloud n)
    (e:Fin n≃{z:Site//z∈E.val.val.2}):
    actualTupleMoveMass f (orderedToTupleSource n ⟨E,e⟩).val=
      ENNReal.ofReal (tupleMarkedCloudRealMass f E/(n.factorial:ℝ)):=by
  let m:=orderedToTupleSource n ⟨E,e⟩
  let x:=m.val.val.1
  let i:=m.val.val.2.1
  let y:=m.val.val.2.2
  have hx:Function.Injective x:=m.property
  have hix:x i=(0,0):=m.val.property.1
  have hxy:neighbor (0,0) y:=m.val.property.2
  have hy0:y≠x i:=by rw [hix];exact tupleAnchoredNeighbor_nonzero y hxy
  have hB:tupleCloud x=E.val.val.2:=tupleCloud_ofOrdering E.val.val.2 e
  change ENNReal.ofReal (‖tupleZeroExtension f x-tupleZeroExtension f (Function.update x i y)‖^2)=_
  unfold tupleMarkedCloudRealMass
  change _=ENNReal.ofReal ((if y∈E.val.val.2 then ‖f E.val.val.2‖^2 else ‖f E.val.val.2-f (swapSet (0,0) y E.val.val.2)‖^2)/(n.factorial:ℝ))
  by_cases hy:y∈E.val.val.2
  · rw [if_pos hy,tupleMove_collision_value f x hx i y (hB.symm ▸ hy) hy0,hB,norm_div,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (by positivity)]
  · have hy':y∉tupleCloud x:=by rwa [hB]
    rw [if_neg hy,tupleMove_noncollision_value f x hx i y hy',hix,hB,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (by positivity)]

theorem tupleSourceOrderSum {n:ℕ} (f:Finset Site→ℂ) (E:ActualTupleMarkedCloud n):
    (∑' e:Fin n≃{z:Site//z∈E.val.val.2},actualTupleMoveMass f (orderedToTupleSource n ⟨E,e⟩).val)
      =ENNReal.ofReal (tupleMarkedCloudRealMass f E):=by
  classical
  simp_rw [tupleSourceOrderedMass]
  rw [tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>div_nonneg (tupleMarkedCloudRealMass_nonneg f E) (by positivity)),
    Finset.sum_const,Finset.card_univ,tupleOrdering_card _ E.property.2.1,nsmul_eq_mul]
  have h:0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
  congr 1
  field_simp

theorem tupleInjectiveSourceEnergy_exact (n:ℕ) (f:Finset Site→ℂ):
    (∑' m:ActualTupleMove n,tupleInjectiveSourceMass f m)=
      ∑' E:ActualTupleMarkedCloud n,ENNReal.ofReal (tupleMarkedCloudRealMass f E):=by
  classical
  let S:Set (ActualTupleMove n):={m|Function.Injective m.val.1}
  have hs:Function.support (tupleInjectiveSourceMass f)⊆S:=by
    intro m hm
    by_contra h
    change ¬Function.Injective m.val.1 at h
    exact hm (by unfold tupleInjectiveSourceMass;rw [if_neg h])
  rw [←tsum_subtype_eq_of_support_subset hs]
  change (∑' m:ActualTupleInjectiveSource n,tupleInjectiveSourceMass f m.val)=_
  have he:∀ m:ActualTupleInjectiveSource n,tupleInjectiveSourceMass f m.val=actualTupleMoveMass f m.val:=by
    intro m;unfold tupleInjectiveSourceMass;rw [if_pos m.property]
  simp_rw [he]
  rw [←(actualTupleSourceEquiv n).symm.tsum_eq (fun m:ActualTupleInjectiveSource n=>actualTupleMoveMass f m.val)]
  change (∑' a:Σ E:ActualTupleMarkedCloud n,Fin n≃{z:Site//z∈E.val.val.2},actualTupleMoveMass f (orderedToTupleSource n a).val)=_
  rw [ENNReal.tsum_sigma (f:=fun (E:ActualTupleMarkedCloud n) (e:Fin n≃{z:Site//z∈E.val.val.2})=>actualTupleMoveMass f (orderedToTupleSource n ⟨E,e⟩).val)]
  simp_rw [tupleSourceOrderSum]

#print axioms tupleSourceOrderSum
#print axioms tupleInjectiveSourceEnergy_exact
end
end ASEPTwoPin
