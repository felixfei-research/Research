import ASEPActualReferenceFiberEnergyExact
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualReferenceMarkedInner (f g:Finset Site→ℂ) (e:MarkedEdge):ℂ:=
  star (f e.2)*(g e.2-g (swapSet e.1.1 e.1.2 e.2))

theorem actualReferenceMarkedInner_covariant (χ:(Fin 2→ℤ)→ℂ) (f g:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hg:actualFiberCovariant χ g) (hχ:∀p,‖χ p‖=1)
    (e:MarkedEdge) (p:Fin 2→ℤ):
    actualReferenceMarkedInner f g (jointMarkedShift p e)=actualReferenceMarkedInner f g e:=by
  have hu:star (χ p)*χ p=1:=by
    have hn:=congrArg (fun x:ℝ=>x^2) (hχ p)
    change ‖χ p‖^2=(1:ℝ)^2 at hn
    rw [Complex.sq_norm,Complex.normSq_apply] at hn
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> nlinarith
  unfold actualReferenceMarkedInner jointMarkedShift
  rw [←jointShiftCloud_swap,hf,hg,hg,←mul_sub,star_mul]
  calc
    _= (star (χ p)*χ p)*(star (f e.2)*(g e.2-g (swapSet e.1.1 e.1.2 e.2))):=by ring
    _=_:=by rw [hu,one_mul]

def actualReferenceFiberBaseSwap (n:ℕ):ActualReferenceFiberBase n≃ActualReferenceFiberBase n where
  toFun a:=⟨⟨(a.val.val.1,swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2),a.val.property⟩,
    (swapSet_card _ _ _).trans a.property.1,(actualReferenceActiveEdges_swap _ _).2 a.property.2⟩
  invFun a:=⟨⟨(a.val.val.1,swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2),a.val.property⟩,
    (swapSet_card _ _ _).trans a.property.1,(actualReferenceActiveEdges_swap _ _).2 a.property.2⟩
  left_inv a:=Subtype.ext (Subtype.ext (Prod.ext rfl (swapSet_inv _ _ _)))
  right_inv a:=Subtype.ext (Subtype.ext (Prod.ext rfl (swapSet_inv _ _ _)))

theorem actualReferenceFiberBaseMarkedInnerSymm (n:ℕ) (f g:Finset Site→ℂ) (a:ActualReferenceFiberBase n):
    actualReferenceMarkedInner f g a.val.val+
      actualReferenceMarkedInner f g ((actualReferenceFiberBaseSwap n) a).val.val=
    star (f a.val.val.2-f (swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2))*
      (g a.val.val.2-g (swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2)):=by
  unfold actualReferenceMarkedInner
  change star (f a.val.val.2)*(g a.val.val.2-g (swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2))+
    star (f (swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2))*
      (g (swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2)-g (swapSet a.val.val.1.1 a.val.val.1.2
        (swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2)))=_
  rw [swapSet_inv,star_sub]
  ring

#print axioms actualReferenceMarkedInner_covariant
#print axioms actualReferenceFiberBaseMarkedInnerSymm
end
end ASEPTwoPin
