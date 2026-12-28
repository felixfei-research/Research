import ASEPActualReferenceFiberInnerMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualReferenceFiberQInner (n:ℕ) (f g:Finset Site→ℂ):ℂ:=
  ∑'A:JointDegreeRep n,star (f A.val.val.val)*(actualReferenceQ0 n g A.val.val.val)

theorem actualReferenceFiberInnerExact (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f g:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hg:actualFiberCovariant χ g) (hχ:∀p,‖χ p‖=1)
    (hfM:actualFiberMass n f≠⊤) (hgE:actualFiberEnergy n g≠⊤):
    actualReferenceFiberQInner n f g=∑'a:ActualReferenceFiberBase n,actualReferenceMarkedInner f g a.val.val:=by
  classical
  have hs:Summable (fun a:ActualReferenceFiberBase n=>actualReferenceMarkedInner f g a.val.val):=
    Summable.of_norm (actualReferenceFiberMarkedInnerAbsSummable n hn χ f g hf hχ hfM hgE)
  let T:ActualReferenceFiberEdge n→ℂ:=fun a=>actualReferenceMarkedInner f g (a.2.val,a.1.val.val.val)
  have h:∀a:ActualReferenceFiberEdge n,actualReferenceMarkedInner f g (actualReferenceFiberAnchorEquiv n hn a).val.val=T a:=by
    intro a
    change actualReferenceMarkedInner f g (jointMarkedShift (-jointMarkedOffset (a.2.val,a.1.val.val.val)) (a.2.val,a.1.val.val.val))=_
    exact actualReferenceMarkedInner_covariant χ f g hf hg hχ _ _
  have hT:Summable T:=by
    have hh:Summable fun a:ActualReferenceFiberEdge n=>actualReferenceMarkedInner f g (actualReferenceFiberAnchorEquiv n hn a).val.val:=
      (actualReferenceFiberAnchorEquiv n hn).summable_iff.mpr hs
    simpa only [h] using hh
  rw [←(actualReferenceFiberAnchorEquiv n hn).tsum_eq]
  simp_rw [h]
  rw [hT.tsum_sigma]
  unfold actualReferenceFiberQInner
  apply tsum_congr;intro A
  rw [tsum_fintype]
  change star (f A.val.val.val)*actualReferenceQ0 n g A.val.val.val=
    ∑e:{e:Site×Site//e∈actualReferenceActiveEdges A.val.val.val},actualReferenceMarkedInner f g (e.val,A.val.val.val)
  rw [Finset.sum_coe_sort (actualReferenceActiveEdges A.val.val.val) (fun e=>actualReferenceMarkedInner f g (e,A.val.val.val))]
  unfold actualReferenceQ0
  rw [if_pos A.val.property,Finset.mul_sum]
  rfl

theorem actualReferenceFiberInnerSymmetrized (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f g:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hg:actualFiberCovariant χ g) (hχ:∀p,‖χ p‖=1)
    (hfM:actualFiberMass n f≠⊤) (hgE:actualFiberEnergy n g≠⊤):
    2*actualReferenceFiberQInner n f g=∑'a:ActualReferenceFiberBase n,
    star (f a.val.val.2-f (swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2))*
      (g a.val.val.2-g (swapSet a.val.val.1.1 a.val.val.1.2 a.val.val.2)):=by
  have hs:Summable (fun a:ActualReferenceFiberBase n=>actualReferenceMarkedInner f g a.val.val):=
    Summable.of_norm (actualReferenceFiberMarkedInnerAbsSummable n hn χ f g hf hχ hfM hgE)
  have hss:Summable (fun a:ActualReferenceFiberBase n=>actualReferenceMarkedInner f g ((actualReferenceFiberBaseSwap n) a).val.val):=
    (actualReferenceFiberBaseSwap n).summable_iff.mpr hs
  simp_rw [←actualReferenceFiberBaseMarkedInnerSymm]
  rw [hs.tsum_add hss,(actualReferenceFiberBaseSwap n).tsum_eq (fun a=>actualReferenceMarkedInner f g a.val.val),
    actualReferenceFiberInnerExact n hn χ f g hf hg hχ hfM hgE]
  ring

#print axioms actualReferenceFiberInnerSymmetrized
end
end ASEPTwoPin
