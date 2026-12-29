import ASEPFiniteRangeSupSemigroupTaylor
import ASEPActualPalmInvariantSupMean
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeSupMeanPowerZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (k:ℕ):
    actualPalmSupMean ρ hρ hρ1 (asepFiniteRangeSupCylinderPower ρ D p V g (k+1))=0:=by
  unfold asepFiniteRangeSupCylinderPower
  rw [actualPalmSupMeanCylinder ρ hρ hρ1 _ _ (asepFiniteRangeCylinderIterateSupport ρ D p V g hG (k+1))]
  exact asepFiniteRangeGeneratorEmptyZero ρ D hD p _ _ (asepFiniteRangeCylinderIterateSupport ρ D p V g hG k)

theorem asepFiniteRangeSupMeanSmallCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1) (F:actualPalmCylinderSubmodule):
    actualPalmSupMean ρ hρ hρ1 (asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht (actualPalmCylinderSupInclusion F))=
      actualPalmSupMean ρ hρ hρ1 (actualPalmCylinderSupInclusion F):=by
  obtain ⟨V,g,hG,he⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 F
  have hd:actualDegreeAtMost V.card g:=fun B hB=>hG B (fun h=>by have hc:=Finset.card_le_card h;omega)
  let s:=Real.sqrt (ρ*(1-ρ))
  have hF:actualPalmCylinderSupInclusion F=actualPalmSupCylinderClosedVector ρ s V g:=by
    apply Subtype.ext
    apply lp.ext
    exact he
  rw [hF]
  change actualPalmSupMean ρ hρ hρ1 (asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht _) = _
  let M:=actualPalmCylinderUniformBound ρ s V g
  have hM:=actualPalmCylinderUniformBoundEval ρ s V g
  rw [asepFiniteRangeInfiniteSupSemigroupTaylor ρ hρ hρ1 D p hp V V.card g hG (by omega) M hM t ht hsmall,
    (actualPalmSupMean ρ hρ hρ1).map_tsum (asepFiniteRangeSupCylinderTaylorSummable ρ hρ hρ1 D p hp V V.card g hG (by omega) M hM t ht hsmall)]
  rw [tsum_eq_single 0]
  · simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,Complex.ofReal_one,one_smul]
    rfl
  · intro k hk
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk
    rw [map_smul,asepFiniteRangeSupMeanPowerZero ρ hρ hρ1 D hD p V g hG j,smul_zero]

theorem asepFiniteRangeSupMeanSmall (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1) (F:actualPalmCylinderSupClosure):
    actualPalmSupMean ρ hρ hρ1 (asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht F)=actualPalmSupMean ρ hρ hρ1 F:=by
  refine actualPalmCylinderSupInclusionDense.induction_on (p:=fun G=>actualPalmSupMean ρ hρ hρ1
    (asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht G)=actualPalmSupMean ρ hρ hρ1 G) F ?_ ?_
  · exact isClosed_eq ((actualPalmSupMean ρ hρ hρ1).continuous.comp (asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht).continuous) (actualPalmSupMean ρ hρ hρ1).continuous
  · exact asepFiniteRangeSupMeanSmallCylinder ρ hρ hρ1 D hD p hp t ht hsmall

#print axioms asepFiniteRangeSupMeanPowerZero
#print axioms asepFiniteRangeSupMeanSmall
end
end ASEPTwoPin
