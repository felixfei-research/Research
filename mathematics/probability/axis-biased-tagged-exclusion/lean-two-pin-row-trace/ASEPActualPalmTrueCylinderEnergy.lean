import ASEPActualPalmWeightedDirectionEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmTagSquareNonneg (ρ s:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (V:Finset Site) (g:Finset Site→ℂ) (j:TaggedShiftKind):
    0≤actualPalmTagSpectatorSquare ρ s V g j:=by
  unfold actualPalmTagSpectatorSquare actualVacancyLocalDirectedSquare
  dsimp only
  apply Finset.sum_nonneg;intro m _
  apply mul_nonneg
  · unfold actualBernoulliProductWeight
    apply Finset.prod_nonneg;intro i _;cases m i <;> simp [actualBulkBernoulliWeight,hρ,sub_nonneg.mpr hρ1]
  · apply Finset.sum_nonneg;intro b _
    have hsub:0≤1-ρ:=sub_nonneg.mpr hρ1
    cases b <;> simp [actualBulkBernoulliWeight,actualBulkOccupancy] <;> positivity

theorem actualPalmCylinderGeneratorTrueEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    ENNReal.ofReal (-actualPalmCylinderGeneratorRealPair ρ (Real.sqrt (ρ*(1-ρ))) p V g)=
      actualPalmCylinderCarreDuChamp ρ p V g:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.mpr (mul_pos hρ (sub_pos.mpr hρ1))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le))
  rw [actualPalmCylinderGeneratorRealPairEnergy ρ s hs hχ p V g hG,actualPalmCylinderCarreDuChampExact ρ hρ hρ1 p hp V g hG]
  unfold actualPalmCylinderGeneratorSquare actualPalmSymmetricCoefficientEnergy
  rw [actualPalmWeightedSqueezedRateSum p hp g,Finset.sum_div]
  let B:=fun i:Fin 4=>∑'x:Site,actualPalmBulkDirectedSiteSquare ρ s V g (actualPalmNearestDirection i) x
  let T:=fun i:Fin 4=>actualPalmTagSpectatorSquare ρ s V g (actualNearestTagKind i)
  have hB:∀i,0≤B i:=fun i=>tsum_nonneg (actualPalmBulkSiteSquareNonneg ρ s hρ.le hρ1.le V g _)
  have hT:∀i,0≤T i:=fun i=>actualPalmTagSquareNonneg ρ s hρ.le hρ1.le V g _
  change ENNReal.ofReal (∑i:Fin 4,p i*(B i+T i)/2)=_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>div_nonneg (mul_nonneg (hp i) (add_nonneg (hB i) (hT i))) (by norm_num)),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show p i*(B i+T i)/2=(p i/2)*(B i+T i) by ring,
    ENNReal.ofReal_mul (div_nonneg (hp i) (by norm_num)),ENNReal.ofReal_add (hB i) (hT i),mul_add]
  have hB' := actualPalmBulkDirectionSquareCoefficient ρ s hρ.le hρ1.le hs hχ V g hG
    (actualPalmNearestDirection i) (actualPalmDirection_nonzero (actualNearestTagKind i))
  change ENNReal.ofReal (B i)=(1/2:ℝ≥0∞)*actualPalmDirectionBondSum (actualPalmNearestDirection i) g at hB'
  rw [hB']
  have hhalf:ENNReal.ofReal (1/2:ℝ)=(1/2:ℝ≥0∞):=by norm_num [ENNReal.ofReal_div_of_pos]
  rw [←mul_assoc,←hhalf,←ENNReal.ofReal_mul (div_nonneg (hp i) (by norm_num)),
    show (p i/2)*(1/2)=p i/4 by ring]
  congr 1
  unfold T
  rw [actualPalmTagSpectatorSquareForm,←actualPalmNearestLandingDirection]
  let U:=actualPalmTagSupport V (actualNearestTagKind i)
  let a:=actualNearestLanding i
  let S:=U.erase a
  let d:=actualPalmTaggedDifference (actualNearestTagKind i) g
  have hU:U⊆insert a S:=by
    intro x hx
    by_cases he:x=a <;> simp [S,he,hx]
  have hd:∀C,¬C⊆insert a S→d C=0:=fun C hc=>actualPalmTagSupportExact V g hG _ C (fun h=>hc (h.trans hU))
  change ENNReal.ofReal (p i/2)*ENNReal.ofReal (actualVacancySpectatorForm ρ s (actualVacancySiteCoefficients S a d))=
    ENNReal.ofReal (p i/2)*actualPalmTaggedVacancyEnergy ρ a (actualNearestTagKind i) (actualCloudDegreeRestriction g)
  rw [actualVacancyFiniteSupportLift S a (Finset.notMem_erase _ _) d hd ρ hρ hρ1]
  unfold actualPalmTaggedVacancyEnergy
  rw [actualPalmFullTagDegreeRestriction]

theorem actualPalmTrueCylinderReferenceComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    min (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8)) *
      (∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction g n))≤
      250*ENNReal.ofReal (-actualPalmCylinderGeneratorRealPair ρ (Real.sqrt (ρ*(1-ρ))) p V g) ∧
    ENNReal.ofReal (-actualPalmCylinderGeneratorRealPair ρ (Real.sqrt (ρ*(1-ρ))) p V g)≤
      (40*max (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))+
      4*(∑i:Fin 4,ENNReal.ofReal (p i/2)))*
      (∑'n:ℕ,((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n (actualCloudDegreeRestriction g n)):=by
  rw [actualPalmCylinderGeneratorTrueEnergy ρ hρ hρ1 p hp V g hG]
  exact actualPalmCylinderEnergyComparison ρ hρ hρ1 p hp V g hG

#print axioms actualPalmCylinderGeneratorTrueEnergy
#print axioms actualPalmTrueCylinderReferenceComparison
end
end ASEPTwoPin
