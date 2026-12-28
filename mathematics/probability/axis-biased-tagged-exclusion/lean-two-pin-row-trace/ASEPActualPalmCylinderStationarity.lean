import ASEPActualPalmCloudLocalMean
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmBulkDirectedSiteMean (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (z x:Site):ℂ:=
  if x=0 ∨ x= -z then 0 else
    actualBulkSpectatorDirectedMean ρ s (actualSiteSpectatorCoefficients
      ((V.erase (squeezeSite x)).erase (squeezeSite (x+z))) (squeezeSite x) (squeezeSite (x+z)) g)

theorem actualPalmBulkDirectedSiteMeanExact (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (g:Finset Site→ℂ) (z x:Site):
    actualPalmBulkDirectedSiteMean ρ s V g z x=
      (s:ℂ)*actualPuncturedDifference z (actualPuncturedSingletonCoefficient g) x:=by
  unfold actualPalmBulkDirectedSiteMean actualPuncturedDifference
  split_ifs with h
  · simp
  · rw [actualBulkSpectatorSiteMeanExact _ _ _ _ ρ s hs hχ]
    have hx:x≠0:=fun h'=>h (Or.inl h')
    have hy:x+z≠0:=fun h'=>h (Or.inr (eq_neg_of_add_eq_zero_left h'))
    simp [actualPuncturedSingletonCoefficient,hx,hy]

def actualPalmTagDirectionMean (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (j:TaggedShiftKind):ℂ:=
  actualVacancySpectatorMean ρ s (actualVacancySiteCoefficients
    ((actualPalmTagSupport V j).erase (squeezeSite (actualPalmDirection j)))
    (squeezeSite (actualPalmDirection j)) (actualPalmTaggedDifference j g))

theorem actualPalmTagDirectionMeanExact (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (g:Finset Site→ℂ) (j:TaggedShiftKind):
    actualPalmTagDirectionMean ρ s V g j=-(s:ℂ)*
      (actualPuncturedSingletonCoefficient g (-actualPalmDirection j)-actualPuncturedSingletonCoefficient g (actualPalmDirection j)):=by
  unfold actualPalmTagDirectionMean
  rw [actualVacancySpectatorSiteMeanExact _ _ _ ρ s hs hχ,actualPalmTagEmptyDifference,actualPalmTagSingletonDifference]
  simp [actualVacancyLocalEmpty,actualPuncturedSingletonCoefficient,actualPalmDirection_nonzero,neg_ne_zero.mpr (actualPalmDirection_nonzero j)]

theorem actualPalmCylinderDirectionMeanZero (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (j:TaggedShiftKind):
    (∑'x:Site,actualPalmBulkDirectedSiteMean ρ s V g (actualPalmDirection j) x)+actualPalmTagDirectionMean ρ s V g j=0:=by
  simp_rw [actualPalmBulkDirectedSiteMeanExact ρ s hs hχ]
  rw [tsum_mul_left,actualPuncturedDivergence _ (actualPalmDirection_nonzero j) _ (actualPuncturedSingletonSummable V g hG) (by simp [actualPuncturedSingletonCoefficient]),
    actualPalmTagDirectionMeanExact ρ s hs hχ]
  ring

def actualPalmCylinderGeneratorMean (ρ s:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):ℂ:=
  ∑i:Fin 4,(p i:ℂ)*((∑'x:Site,actualPalmBulkDirectedSiteMean ρ s V g (actualPalmDirection (actualNearestTagKind i)) x)+
    actualPalmTagDirectionMean ρ s V g (actualNearestTagKind i))

theorem actualPalmCylinderGeneratorMeanZero (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (p:Fin 4→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    actualPalmCylinderGeneratorMean ρ s p V g=0:=by
  unfold actualPalmCylinderGeneratorMean
  simp_rw [actualPalmCylinderDirectionMeanZero ρ s hs hχ V g hG,mul_zero]
  simp

#print axioms actualPalmBulkDirectedSiteMeanExact
#print axioms actualPalmTagDirectionMeanExact
#print axioms actualPalmCylinderDirectionMeanZero
#print axioms actualPalmCylinderGeneratorMeanZero
end
end ASEPTwoPin
