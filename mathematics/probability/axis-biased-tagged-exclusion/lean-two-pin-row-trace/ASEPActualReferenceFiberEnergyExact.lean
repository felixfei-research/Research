import ASEPActualReferenceFiberEdgeGeometry
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualReferenceFiberBaseEnergy (n:ℕ) (f:Finset Site→ℂ):
    actualFiberEnergy n f=∑'e:ActualReferenceFiberBase n,fullMarkedMass n f e.val.val:=by
  classical
  let S:Set JointMarkedBase:={e|e.val.2.card=n∧e.val.1∈actualReferenceActiveEdges e.val.2}
  have hs:Function.support (fun e:JointMarkedBase=>fullMarkedMass n f e.val)⊆S:=by
    intro e he
    by_contra h
    by_cases hm:neighbor e.val.1.1 e.val.1.2 ∧ e.val.2.card=n
    · have hnot:e.val.1∉actualReferenceActiveEdges e.val.2:=fun hx=>h ⟨hm.2,hx⟩
      have hsame:e.val.1.1∈e.val.2↔e.val.1.2∈e.val.2:=by
        by_contra hn
        exact hnot ((actualReferenceActiveEdges_mem e.val.2 e.val.1).mpr ⟨hm.1,hn⟩)
      apply he
      change fullMarkedMass n f e.val=0
      unfold fullMarkedMass markedNorm
      rw [if_pos hm,swapSet_fixed_of_both _ _ _ hsame];simp
    · exact he (by change fullMarkedMass n f e.val=0;unfold fullMarkedMass;rw [if_neg hm])
  unfold actualFiberEnergy
  exact (tsum_subtype_eq_of_support_subset hs).symm

theorem actualReferenceFiberEnergyExact (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hχ:∀p,‖χ p‖=1):
    actualFiberEnergy n f=∑'A:JointDegreeRep n,∑e∈actualReferenceActiveEdges A.val.val.val,
      ENNReal.ofReal (‖f A.val.val.val-f (swapSet e.1 e.2 A.val.val.val)‖^2):=by
  classical
  rw [actualReferenceFiberBaseEnergy]
  rw [←(actualReferenceFiberAnchorEquiv n hn).tsum_eq]
  change (∑'a:ActualReferenceFiberEdge n,fullMarkedMass n f (actualReferenceFiberAnchor n a).val.val)=_
  have h:∀a:ActualReferenceFiberEdge n,fullMarkedMass n f (actualReferenceFiberAnchor n a).val.val=
      ENNReal.ofReal (‖f a.1.val.val.val-f (swapSet a.2.val.1 a.2.val.2 a.1.val.val.val)‖^2):=by
    intro a
    let e:MarkedEdge:=(a.2.val,a.1.val.val.val)
    change fullMarkedMass n f (jointMarkedShift (-jointMarkedOffset e) e)=_
    rw [fullMarkedMass_covariant n χ f hf hχ]
    unfold fullMarkedMass
    rw [if_pos ⟨((actualReferenceActiveEdges_mem _ _).mp a.2.property).1,a.1.val.property⟩]
    rfl
  simp_rw [h]
  rw [ENNReal.tsum_sigma (f:=fun (A:JointDegreeRep n) (e:{e:Site×Site//e∈actualReferenceActiveEdges A.val.val.val})=>ENNReal.ofReal
    (‖f A.val.val.val-f (swapSet e.val.1 e.val.2 A.val.val.val)‖^2))]
  apply tsum_congr;intro A
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (actualReferenceActiveEdges A.val.val.val) (fun e=>ENNReal.ofReal (‖f A.val.val.val-f (swapSet e.1 e.2 A.val.val.val)‖^2))

#print axioms actualReferenceFiberEnergyExact
end
end ASEPTwoPin
