import ASEPActualDegreeOneUniformSpatialOperator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualScalarMovePair (f g:Site→ℂ) (e:Site≃Site):ℂ:=
  ∑'a:Site,star (g a)*(f (e a)-f a)

def actualScalarMoveGradientPair (f g:Site→ℂ) (e:Site≃Site):ℂ:=
  ∑'a:Site,star (g (e a)-g a)*(f (e a)-f a)

theorem actualScalarMovePairSkew (f g:Site→ℂ) (e:Site≃Site) (R:Finset Site) (hR:∀a∉R,g a=0):
    actualScalarMovePair f g e-actualScalarMovePair f g e.symm=∑'a:Site,actualDegreeOneSkewEdge f g a (e a):=by
  let P:=fun a:Site=>star (g a)*f (e a)
  let Q:=fun a:Site=>star (g a)*f (e.symm a)
  let H:=fun a:Site=>star (g a)*f a
  have hP:Summable P:=summable_of_ne_finset_zero (s:=R) (fun a ha=>by simp [P,hR a ha])
  have hQ:Summable Q:=summable_of_ne_finset_zero (s:=R) (fun a ha=>by simp [Q,hR a ha])
  have hH:Summable H:=summable_of_ne_finset_zero (s:=R) (fun a ha=>by simp [H,hR a ha])
  unfold actualScalarMovePair
  simp_rw [mul_sub]
  change (∑'a,(P a-H a))-(∑'a,(Q a-H a))=_
  rw [hP.tsum_sub hH,hQ.tsum_sub hH]
  have hh:(∑'a,Q a)=∑'a:Site,star (g (e a))*f a:=by
    rw [←e.tsum_eq Q]
    apply tsum_congr
    intro a
    simp [Q]
  rw [show (∑'a,P a)-(∑'a,H a)-((∑'a,Q a)-(∑'a,H a))=(∑'a,P a)-(∑'a,Q a) by ring,hh]
  have hQ':Summable (fun a:Site=>star (g (e a))*f a):=by
    have hh:=hQ.comp_injective e.injective
    change Summable (fun a=>Q (e a)) at hh
    simpa [Q] using hh
  rw [←hP.tsum_sub hQ']
  rfl

theorem actualScalarMovePairSymmetric (f g:Site→ℂ) (e:Site≃Site) (R:Finset Site) (hR:∀a∉R,g a=0):
    actualScalarMovePair f g e+actualScalarMovePair f g e.symm= -actualScalarMoveGradientPair f g e:=by
  let P:=fun a:Site=>star (g a)*f (e a)
  let Q:=fun a:Site=>star (g a)*f (e.symm a)
  let H:=fun a:Site=>star (g a)*f a
  have hP:Summable P:=summable_of_ne_finset_zero (s:=R) (fun a ha=>by simp [P,hR a ha])
  have hQ:Summable Q:=summable_of_ne_finset_zero (s:=R) (fun a ha=>by simp [Q,hR a ha])
  have hH:Summable H:=summable_of_ne_finset_zero (s:=R) (fun a ha=>by simp [H,hR a ha])
  have hQ':Summable (fun a:Site=>Q (e a)):=hQ.comp_injective e.injective
  have hH':Summable (fun a:Site=>H (e a)):=hH.comp_injective e.injective
  unfold actualScalarMovePair actualScalarMoveGradientPair
  simp_rw [mul_sub,star_sub,sub_mul]
  change (∑'a,(P a-H a))+(∑'a,(Q a-H a))= -(∑'a:Site,(star (g (e a))*f (e a)-star (g a)*f (e a)-
    (star (g (e a))*f a-star (g a)*f a)))
  have he (a:Site):star (g (e a))*f (e a)-star (g a)*f (e a)-(star (g (e a))*f a-star (g a)*f a)=H (e a)-P a-(Q (e a)-H a):=by
    simp [H,P,Q]
  simp_rw [he]
  rw [hP.tsum_sub hH,hQ.tsum_sub hH,(hH'.sub hP).tsum_sub (hQ'.sub hH),hH'.tsum_sub hP,hQ'.tsum_sub hH,e.tsum_eq H,e.tsum_eq Q]
  ring

#print axioms actualScalarMovePairSkew
#print axioms actualScalarMovePairSymmetric
end
end ASEPTwoPin
