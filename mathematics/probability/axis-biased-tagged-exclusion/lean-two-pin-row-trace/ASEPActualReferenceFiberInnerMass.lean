import ASEPActualReferenceFiberInnerGeometry
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualReferenceFiberBaseMass (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hχ:∀p,‖χ p‖=1):
    (∑'a:ActualReferenceFiberBase n,ENNReal.ofReal (‖f a.val.val.2‖^2))≤
      (8*n:ℕ)*actualFiberMass n f:=by
  rw [←(actualReferenceFiberAnchorEquiv n hn).tsum_eq]
  have h:∀a:ActualReferenceFiberEdge n,ENNReal.ofReal (‖f (actualReferenceFiberAnchorEquiv n hn a).val.val.2‖^2)=
    ENNReal.ofReal (‖f a.1.val.val.val‖^2):=by
    intro a
    change ENNReal.ofReal (‖f (jointShiftCloud (-jointMarkedOffset (a.2.val,a.1.val.val.val)) a.1.val.val.val)‖^2)=_
    rw [hf,norm_mul,hχ,one_mul]
  simp_rw [h]
  rw [ENNReal.tsum_sigma (f:=fun (A:JointDegreeRep n) (_:{e:Site×Site//e∈actualReferenceActiveEdges A.val.val.val})=>ENNReal.ofReal (‖f A.val.val.val‖^2))]
  unfold actualFiberMass
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum;intro A
  rw [tsum_fintype,Finset.sum_coe_sort (actualReferenceActiveEdges A.val.val.val) (fun _=>ENNReal.ofReal (‖f A.val.val.val‖^2)),
    Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_right'
  exact_mod_cast (actualReferenceActiveEdges_card A.val.val.val).trans_eq (by rw [A.val.property])

theorem actualReferenceFiberBaseGradient (n:ℕ) (f:Finset Site→ℂ):
    (∑'a:ActualReferenceFiberBase n,ENNReal.ofReal (‖f a.val.val.2-f (swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2)‖^2))=
      actualFiberEnergy n f:=by
  rw [actualReferenceFiberBaseEnergy]
  apply tsum_congr;intro a
  unfold fullMarkedMass markedNorm
  rw [if_pos ⟨((actualReferenceActiveEdges_mem _ _).mp a.property.2).1,a.property.1⟩]

theorem actualReferenceFiberMarkedInnerAbsSummable (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f g:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hχ:∀p,‖χ p‖=1) (hfM:actualFiberMass n f≠⊤) (hgE:actualFiberEnergy n g≠⊤):
    Summable fun a:ActualReferenceFiberBase n=>‖actualReferenceMarkedInner f g a.val.val‖:=by
  have hterm:∀a:ActualReferenceFiberBase n,ENNReal.ofReal (‖actualReferenceMarkedInner f g a.val.val‖)≤
    ENNReal.ofReal (‖f a.val.val.2‖^2)+ENNReal.ofReal (‖g a.val.val.2-g (swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2)‖^2):=by
    intro a
    rw [actualReferenceMarkedInner,norm_mul,norm_star,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖f a.val.val.2‖-‖g a.val.val.2-g (swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2)‖)])
  have hfin:(∑'a:ActualReferenceFiberBase n,ENNReal.ofReal (‖actualReferenceMarkedInner f g a.val.val‖))≠⊤:=by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hterm)
    rw [ENNReal.tsum_add,actualReferenceFiberBaseGradient]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hfM) (actualReferenceFiberBaseMass n hn χ f hf hχ),hgE⟩
  let q:ActualReferenceFiberBase n→NNReal:=fun a=>‖actualReferenceMarkedInner f g a.val.val‖₊
  have hq:Summable q:=ENNReal.tsum_coe_ne_top_iff_summable.mp (by simp_rw [ENNReal.coe_nnreal_eq];exact hfin)
  exact NNReal.summable_coe.mpr hq

#print axioms actualReferenceFiberBaseMass
#print axioms actualReferenceFiberMarkedInnerAbsSummable
end
end ASEPTwoPin
