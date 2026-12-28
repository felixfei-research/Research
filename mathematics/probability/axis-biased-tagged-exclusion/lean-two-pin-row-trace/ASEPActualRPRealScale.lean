import ASEPActualCutoffFiniteGapPhysical
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace (Finset Site) := ⊤

theorem actualRPForm_realScale_left (s:ℝ) (f g:Finset Site→ℂ):
    actualRPFormL2 (fun B=>(s:ℂ)*f B) g=(s:ℂ)*actualRPFormL2 f g:=by
  have hs:star (s:ℂ)=(s:ℂ):=by change (starRingEnd ℂ) (s:ℂ)=_; exact Complex.conj_ofReal s
  have h1:∀B,translatedFormTerm (fun X=>(s:ℂ)*f X) g B=(s:ℂ)*translatedFormTerm f g B:=by
    intro B;unfold translatedFormTerm;ring
  have h2:∀B,translatedFormTerm g (fun X=>(s:ℂ)*f X) B=(s:ℂ)*translatedFormTerm g f B:=by
    intro B;unfold translatedFormTerm;rw [star_mul,hs];ring
  unfold actualRPFormL2
  simp_rw [h1,h2,integral_const_mul,star_mul,hs]
  ring

theorem actualRPForm_diagonal_re_zero (g:Finset Site→ℂ):(actualRPFormL2 g g).re=0:=by
  have h:=actualRPFormL2_skew g g
  have hh:=congrArg Complex.re h
  change (actualRPFormL2 g g).re=(-(starRingEnd ℂ) (actualRPFormL2 g g)).re at hh
  simp only [Complex.neg_re,Complex.conj_re] at hh
  linarith

#print axioms actualRPForm_realScale_left
#print axioms actualRPForm_diagonal_re_zero
end
end ASEPTwoPin
