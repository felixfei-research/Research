import ASEPActualPalmBulkCylinderPhysicalEval
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualVacancySpectatorConfig (S:Finset Site) (a:Site) (m:({z:Site//z∈S})→Bool) (v:Bool) (x:Site):Bool:=
  if x=a then v else actualCylinderMaskExtend S m x

def actualVacancySpectatorValue (ρ s:ℝ) (S:Finset Site) (a:Site) (g:Finset Site→ℂ) (m:({z:Site//z∈S})→Bool) (v:Bool):ℂ:=
  actualVacancyLocalExpansion ρ s
    (actualVacancySpectatorSlice ρ s (actualVacancySiteCoefficients S a g) m false)
    (actualVacancySpectatorSlice ρ s (actualVacancySiteCoefficients S a g) m true) v

theorem actualVacancySpectatorPhysicalEval (ρ s:ℝ) (S:Finset Site) (a:Site) (ha:a∉S) (g:Finset Site→ℂ)
    (m:({z:Site//z∈S})→Bool) (v:Bool):
    actualCylinderEval ρ s (insert a S) g (actualVacancySpectatorConfig S a m v)=
      actualVacancySpectatorValue ρ s S a g m v:=by
  rw [actualVacancySpectatorEvalExact ρ s S a ha]
  unfold actualVacancySpectatorValue
  have hm:(fun x:{z:Site//z∈S}=>actualVacancySpectatorConfig S a m v x.val)=m:=by
    funext x
    have hax:x.val≠a:=fun he=>ha (he ▸ x.property)
    simp [actualVacancySpectatorConfig,actualCylinderMaskExtend,hax,x.property]
  rw [hm]
  simp [actualVacancySpectatorConfig]

theorem actualPalmTagCylinderPhysicalTriple (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ))
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (j:TaggedShiftKind)
    (m:({z:Site//z∈(actualPalmTagSupport V j).erase (squeezeSite (actualPalmDirection j))})→Bool) (v:Bool):
    let a:=squeezeSite (actualPalmDirection j)
    let S:=(actualPalmTagSupport V j).erase a
    let u:=actualVacancySpectatorValue ρ s S a g m v
    let d:=actualVacancySpectatorValue ρ s S a (actualPalmTaggedDifference j g) m v
    let d2:=actualVacancySpectatorValue ρ s S a (actualPalmTaggedDifference j (actualCylinderSquaredCoefficient ρ s V g)) m v
    d2=(‖u+d‖^2-‖u‖^2:ℝ):=by
  dsimp only
  let a:=squeezeSite (actualPalmDirection j)
  let U:=actualPalmTagSupport V j
  let S:=U.erase a
  let η:=actualVacancySpectatorConfig S a m v
  have ha:a∉S:=by simp [S]
  have hU:U⊆insert a S:=by
    intro x hx
    by_cases h:x=a <;> simp [S,h,hx]
  have hV:V⊆U:=Finset.subset_union_left
  have hd:=actualPalmTagSupportExact V g hG j
  let g2:=actualCylinderSquaredCoefficient ρ s V g
  have hd2:=actualPalmTagSupportExact V g2 (actualCylinderSquaredSupport ρ s V g) j
  have h1:actualVacancySpectatorValue ρ s S a g m v=actualCylinderEval ρ s V g η:=by
    rw [←actualVacancySpectatorPhysicalEval ρ s S a ha]
    exact (actualCylinderEvalEnlarge ρ s V _ (hV.trans hU) g hG η).symm
  have h2:actualVacancySpectatorValue ρ s S a (actualPalmTaggedDifference j g) m v=
      actualCylinderEval ρ s V g (η∘actualPalmSiteEquiv j)-actualCylinderEval ρ s V g η:=by
    rw [←actualVacancySpectatorPhysicalEval ρ s S a ha,
      ←actualCylinderEvalEnlarge ρ s U _ hU _ hd η,actualPalmTaggedDifferenceEval ρ s V j g hG]
  have h3:actualVacancySpectatorValue ρ s S a (actualPalmTaggedDifference j g2) m v=
      actualCylinderEval ρ s V g2 (η∘actualPalmSiteEquiv j)-actualCylinderEval ρ s V g2 η:=by
    rw [←actualVacancySpectatorPhysicalEval ρ s S a ha,
      ←actualCylinderEvalEnlarge ρ s U _ hU _ hd2 η,actualPalmTaggedDifferenceEval ρ s V j g2 (actualCylinderSquaredSupport ρ s V g)]
  change actualVacancySpectatorValue ρ s S a (actualPalmTaggedDifference j g2) m v=
    (‖actualVacancySpectatorValue ρ s S a g m v+actualVacancySpectatorValue ρ s S a (actualPalmTaggedDifference j g) m v‖^2-
      ‖actualVacancySpectatorValue ρ s S a g m v‖^2:ℝ)
  rw [h3,h1,h2]
  unfold g2
  rw [actualCylinderSquaredEval ρ s hs hχ,actualCylinderSquaredEval ρ s hs hχ]
  push_cast
  congr 4 <;> abel

#print axioms actualVacancySpectatorPhysicalEval
#print axioms actualPalmTagCylinderPhysicalTriple
end
end ASEPTwoPin
