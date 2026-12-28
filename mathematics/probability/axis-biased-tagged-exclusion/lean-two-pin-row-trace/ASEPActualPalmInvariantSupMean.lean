import ASEPActualPalmSupSemigroupTaylor
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmL2CoeffEval (B:Finset Site):GlobalCloudL2→L[ℂ]ℂ:=
  (LinearMap.mkContinuous {toFun:=fun F=>F B,map_add':=by intros;rfl,map_smul':=by intros;rfl} 1
    (fun F=>by simpa only [one_mul] using lp.norm_apply_le_norm (p:=(2:ℝ≥0∞)) (by norm_num) F B))

def actualPalmSupMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):actualPalmCylinderSupClosure→L[ℂ]ℂ:=
  (actualPalmL2CoeffEval ∅).comp (actualPalmSupClosureL2Map ρ hρ hρ1)

theorem actualPalmSupMeanCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    actualPalmSupMean ρ hρ hρ1 (actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g)=g ∅:=by
  unfold actualPalmSupMean
  rw [ContinuousLinearMap.comp_apply,actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hG]
  rfl

theorem actualPalmSupMeanPowerZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (V:Finset Site)
    (d:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hd:actualDegreeAtMost d g) (k:ℕ):
    actualPalmSupMean ρ hρ hρ1 (actualPalmSupCylinderPower ρ p V g (k+1))=0:=by
  unfold actualPalmSupCylinderPower
  rw [actualPalmSupMeanCylinder ρ hρ hρ1 _ _ (actualPalmCylinderIterateSupportDegree ρ p V d g hG hd (k+1)).1]
  exact actualPalmGeneratorEmptyCoeffZero ρ hρ hρ1 p _ _ (actualPalmCylinderIterateSupportDegree ρ p V d g hG hd k).1

theorem actualPalmSupMeanSmallCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1) (F:actualPalmCylinderSubmodule):
    actualPalmSupMean ρ hρ hρ1 (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht (actualPalmCylinderSupInclusion F))=
      actualPalmSupMean ρ hρ hρ1 (actualPalmCylinderSupInclusion F):=by
  obtain ⟨V,g,hG,he⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 F
  have hd:actualDegreeAtMost V.card g:=fun B hB=>hG B (fun h=>by have hc:=Finset.card_le_card h;omega)
  let s:=Real.sqrt (ρ*(1-ρ))
  have hF:actualPalmCylinderSupInclusion F=actualPalmSupCylinderClosedVector ρ s V g:=by
    apply Subtype.ext
    apply lp.ext
    exact he
  rw [hF]
  change actualPalmSupMean ρ hρ hρ1 (actualPalmInfiniteSupStep ρ hρ hρ1 p hp t ht _) = _
  let M:=actualPalmCylinderUniformBound ρ s V g
  have hM:=actualPalmCylinderUniformBoundEval ρ s V g
  rw [actualPalmInfiniteSupSemigroupTaylor ρ hρ hρ1 p hp V V.card V.card g hG hd (by omega) M hM t ht hsmall,
    (actualPalmSupMean ρ hρ hρ1).map_tsum (actualPalmSupCylinderTaylorSummable ρ hρ hρ1 p hp V V.card V.card g hG hd (by omega) M hM t ht hsmall)]
  rw [tsum_eq_single 0]
  · simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,Complex.ofReal_one,one_smul]
    rfl
  · intro k hk
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk
    rw [map_smul,actualPalmSupMeanPowerZero ρ hρ hρ1 p V V.card g hG hd j,smul_zero]

theorem actualPalmSupMeanSmall (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1) (F:actualPalmCylinderSupClosure):
    actualPalmSupMean ρ hρ hρ1 (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht F)=actualPalmSupMean ρ hρ hρ1 F:=by
  refine actualPalmCylinderSupInclusionDense.induction_on (p:=fun G=>actualPalmSupMean ρ hρ hρ1
    (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht G)=actualPalmSupMean ρ hρ hρ1 G) F ?_ ?_
  · exact isClosed_eq ((actualPalmSupMean ρ hρ hρ1).continuous.comp (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht).continuous) (actualPalmSupMean ρ hρ hρ1).continuous
  · exact actualPalmSupMeanSmallCylinder ρ hρ hρ1 p hp t ht hsmall

#print axioms actualPalmSupMeanCylinder
#print axioms actualPalmSupMeanPowerZero
#print axioms actualPalmSupMeanSmall
end
end ASEPTwoPin
