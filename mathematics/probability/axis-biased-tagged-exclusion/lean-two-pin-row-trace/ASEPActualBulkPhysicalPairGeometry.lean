import ASEPActualBulkSquaredGlobalCutoffBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem jointShiftCloud_erase (p:Fin 2→ℤ) (B:Finset Site) (v:Site):
    jointShiftCloud p (B.erase v)=(jointShiftCloud p B).erase (jointShiftSite p v):=by
  classical
  ext x
  simp only [jointShiftCloud_mem,Finset.mem_erase]
  constructor
  · rintro ⟨y,⟨hy,hB⟩,rfl⟩
    exact ⟨fun h=>hy (jointShiftSite_inj p h),y,hB,rfl⟩
  · rintro ⟨hx,y,hy,rfl⟩
    exact ⟨y,⟨fun h=>hx (congrArg (jointShiftSite p) h),hy⟩,rfl⟩

abbrev ActualBulkAbsolutePair (n:ℕ) (v:Site):=
    Σ p:Fin 2→ℤ,{B:Finset Site // B.card=n+1∧jointShiftSite p (0,0)∈B∧jointShiftSite p v∈B}

def actualBulkAbsolutePairEquiv (n:ℕ) (v:Site):
    ActualBulkChildPair n v × (Fin 2→ℤ) ≃ ActualBulkAbsolutePair n v where
  toFun a:=⟨a.2,⟨jointShiftCloud a.2 a.1.val,(jointShiftCloud_card _ _).trans a.1.property.1,
    (jointShiftCloud_mem _ _ _).2 ⟨(0,0),a.1.property.2.1,rfl⟩,
    (jointShiftCloud_mem _ _ _).2 ⟨v,a.1.property.2.2,rfl⟩⟩⟩
  invFun a:=⟨⟨jointShiftCloud (-a.1) a.2.val,(jointShiftCloud_card _ _).trans a.2.property.1,
    (jointShiftCloud_mem _ _ _).2 ⟨jointShiftSite a.1 (0,0),a.2.property.2.1,by
      rw [jointShiftSite_add,add_neg_cancel,jointShiftSite_zero]⟩,
    (jointShiftCloud_mem _ _ _).2 ⟨jointShiftSite a.1 v,a.2.property.2.2,by
      rw [jointShiftSite_add,add_neg_cancel,jointShiftSite_zero]⟩⟩,a.1⟩
  left_inv a:=by
    apply Prod.ext
    · apply Subtype.ext
      change jointShiftCloud (-a.2) (jointShiftCloud a.2 a.1.val)=a.1.val
      rw [jointShiftCloud_add,add_neg_cancel,jointShiftCloud_zero']
    · rfl
  right_inv a:=by
    rcases a with ⟨p,B⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      change jointShiftCloud p (jointShiftCloud (-p) B.val)=B.val
      rw [jointShiftCloud_add,neg_add_cancel,jointShiftCloud_zero']

theorem actualBulkAbsolutePair_term (n:ℕ) (v:Site) (f g:Finset Site→ℂ)
    (a:ActualBulkChildPair n v × (Fin 2→ℤ)):
    let b:=actualBulkAbsolutePairEquiv n v a
    star (g b.2.val)*(f (b.2.val.erase (jointShiftSite b.1 v))-f (b.2.val.erase (jointShiftSite b.1 (0,0))))=
      star (g (jointShiftCloud a.2 a.1.val))*
        (f (jointShiftCloud a.2 (a.1.val.erase v))-f (jointShiftCloud a.2 (a.1.val.erase (0,0)))):=by
  dsimp [actualBulkAbsolutePairEquiv]
  rw [jointShiftCloud_erase,jointShiftCloud_erase]

#print axioms actualBulkAbsolutePairEquiv
#print axioms actualBulkAbsolutePair_term
end
end ASEPTwoPin
