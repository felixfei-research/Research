import ASEPActualPalmCylinderSquare
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualBulkSpectatorConfig (S:Finset Site) (a b:Site) (m:({z:Site//z∈S})→Bool) (v w:Bool) (x:Site):Bool:=
  if x=a then v else if x=b then w else actualCylinderMaskExtend S m x

theorem actualBulkSpectatorPhysicalEval (ρ s:ℝ) (V:Finset Site) (a b:Site) (hab:a≠b) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (m:({z:Site//z∈(V.erase a).erase b})→Bool) (v w:Bool):
    actualCylinderEval ρ s V g (actualBulkSpectatorConfig ((V.erase a).erase b) a b m v w)=
      actualBulkComplexBasisExpansion ρ s
        (actualSpectatorSlice ρ s (actualSiteSpectatorCoefficients ((V.erase a).erase b) a b g) m) v w:=by
  let S:=(V.erase a).erase b
  let η:=actualBulkSpectatorConfig S a b m v w
  have ha:a∉S:=by simp [S]
  have hb:b∉S:=by simp [S]
  have hV:V⊆insert a (insert b S):=by
    intro x hx
    by_cases ha':x=a
    · simp [ha']
    · by_cases hb':x=b
      · simp [hb']
      · simp [S,ha',hb',hx]
  rw [actualCylinderEvalEnlarge ρ s V (insert a (insert b S)) hV g hG η,
    actualBulkSpectatorEvalExact ρ s S a b ha hb hab g η]
  have hm:(fun x:{z:Site//z∈S}=>η x.val)=m:=by
    funext x
    have hax:x.val≠a:=fun he=>ha (he ▸ x.property)
    have hbx:x.val≠b:=fun he=>hb (he ▸ x.property)
    simp [η,actualBulkSpectatorConfig,actualCylinderMaskExtend,hax,hbx,x.property]
  rw [hm]
  simp [η,actualBulkSpectatorConfig,hab.symm]
  congr 1

theorem actualBulkSpectatorSquaredEval (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (a b:Site) (hab:a≠b) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (m:({z:Site//z∈(V.erase a).erase b})→Bool) (v w:Bool):
    actualBulkComplexBasisExpansion ρ s
      (actualSpectatorSlice ρ s (actualSiteSpectatorCoefficients ((V.erase a).erase b) a b
        (actualCylinderSquaredCoefficient ρ s V g)) m) v w=
      (‖actualBulkComplexBasisExpansion ρ s
        (actualSpectatorSlice ρ s (actualSiteSpectatorCoefficients ((V.erase a).erase b) a b g) m) v w‖^2:ℝ):=by
  rw [←actualBulkSpectatorPhysicalEval ρ s V a b hab _ (actualCylinderSquaredSupport ρ s V g),actualCylinderSquaredEval ρ s hs hχ,
    actualBulkSpectatorPhysicalEval ρ s V a b hab g hG]

#print axioms actualBulkSpectatorPhysicalEval
#print axioms actualBulkSpectatorSquaredEval
end
end ASEPTwoPin
