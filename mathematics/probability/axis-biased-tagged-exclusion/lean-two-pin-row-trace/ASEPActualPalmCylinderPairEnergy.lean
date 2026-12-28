import ASEPActualPalmBulkDirectionPairEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmBulkDirectionPairExact (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (z:Site) (hz:z≠0):
    2*(∑'x:Site,actualPalmBulkDirectedSitePair ρ s V g z x)=
      (∑'x:Site,actualPalmBulkDirectedSiteMean ρ s V (actualCylinderSquaredCoefficient ρ s V g) z x).re-
      (∑'x:Site,actualPalmBulkDirectedSiteSquare ρ s V g z x):=by
  rw [tsum_eq_sum (s:=actualPalmBulkAffectedSites V z) (fun x h=>(actualPalmBulkSiteSupport ρ s V g hG z hz x h).1),
    tsum_eq_sum (s:=actualPalmBulkAffectedSites V z) (fun x h=>(actualPalmBulkSiteSupport ρ s V _ (actualCylinderSquaredSupport ρ s V g) z hz x h).2.2),
    tsum_eq_sum (s:=actualPalmBulkAffectedSites V z) (fun x h=>(actualPalmBulkSiteSupport ρ s V g hG z hz x h).2.1)]
  rw [Complex.re_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro x _
  exact actualPalmBulkSitePairExact ρ s hs hχ V g hG z hz x

theorem actualPalmCylinderDirectionPairExact (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (j:TaggedShiftKind):
    2*((∑'x:Site,actualPalmBulkDirectedSitePair ρ s V g (actualPalmDirection j) x)+actualPalmTagSpectatorPair ρ s V g j)=
      -((∑'x:Site,actualPalmBulkDirectedSiteSquare ρ s V g (actualPalmDirection j) x)+actualPalmTagSpectatorSquare ρ s V g j):=by
  have hb:=actualPalmBulkDirectionPairExact ρ s hs hχ V g hG (actualPalmDirection j) (actualPalmDirection_nonzero j)
  have ht:=actualPalmTagSpectatorPairExact ρ s hs hχ V g hG j
  have hm:=actualPalmCylinderDirectionMeanZero ρ s hs hχ V (actualCylinderSquaredCoefficient ρ s V g)
    (actualCylinderSquaredSupport ρ s V g) j
  have hr:=congrArg Complex.re hm
  rw [Complex.add_re,Complex.zero_re] at hr
  linarith

def actualPalmCylinderGeneratorRealPair (ρ s:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):ℝ:=
  ∑i:Fin 4,p i*((∑'x:Site,actualPalmBulkDirectedSitePair ρ s V g (actualPalmDirection (actualNearestTagKind i)) x)+
      actualPalmTagSpectatorPair ρ s V g (actualNearestTagKind i))

def actualPalmCylinderGeneratorSquare (ρ s:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):ℝ:=
  ∑i:Fin 4,p i*((∑'x:Site,actualPalmBulkDirectedSiteSquare ρ s V g (actualPalmDirection (actualNearestTagKind i)) x)+
      actualPalmTagSpectatorSquare ρ s V g (actualNearestTagKind i))

theorem actualPalmCylinderGeneratorRealPairEnergy (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (p:Fin 4→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    -actualPalmCylinderGeneratorRealPair ρ s p V g=actualPalmCylinderGeneratorSquare ρ s p V g/2:=by
  unfold actualPalmCylinderGeneratorRealPair actualPalmCylinderGeneratorSquare
  rw [←Finset.sum_neg_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl;intro i _
  have h:=actualPalmCylinderDirectionPairExact ρ s hs hχ V g hG (actualNearestTagKind i)
  linear_combination -(p i/2)*h

#print axioms actualPalmBulkDirectionPairExact
#print axioms actualPalmCylinderDirectionPairExact
#print axioms actualPalmCylinderGeneratorRealPairEnergy
end
end ASEPTwoPin
