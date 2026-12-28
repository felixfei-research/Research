import ASEPActualPalmConstructedFiniteDegreeGenerator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1500000
theorem actualPalmActualPhysicalArrowEnergySum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (T:Fin 4→Finset Site):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let D:=fun (i:Fin 4) (x:Site)=>actualPalmSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,some x)
    (∑i:Fin 4,p i*(∑x∈T i,‖actualPalmSupClosureL2Map ρ hρ hρ1 (D i x)‖^2))≤
      -2*(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let g1:=actualPalmCylinderGenerator ρ p V g
  let V1:=actualPalmCylinderSupport V
  let hG1:=actualPalmCylinderGeneratorSupport ρ p V g hG
  let g2:=actualCylinderSquaredCoefficient ρ s V g
  let H:=actualPalmSupCylinderClosedVector ρ s V1 (actualPalmCylinderGenerator ρ p V g2)
  let Hpair:=actualPalmSupLocalPair V V1 F (actualCylinderEval ρ s V1 g1)
     (actualPalmCylinderEvalObservableSupport ρ s V g) (actualPalmCylinderEvalObservableSupport ρ s V1 g1) _ _
     (actualPalmCylinderUniformBoundEval ρ s V g) (actualPalmCylinderUniformBoundEval ρ s V1 g1)
  let D:=fun (i:Fin 4) (x:Site)=>actualPalmSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,some x)
  let K:=H-(2:ℂ) • Hpair-(∑i:Fin 4,(p i:ℂ) • ∑x∈T i,actualPalmSupNormSquare (D i x))
  let S:=fun j:Fin 4=>T j ∪ actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind j))
  have hS:∀j,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind j))⊆S j:=fun j=>Finset.subset_union_right
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  have hK:∀η,0≤((K:ActualPalmBoundedObservable) η).re:=by
    intro η
    have he1:actualCylinderEval ρ s V1 g1 η=actualPalmFiniteLocalGenerator p S F η:=
      (congrFun (actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p S V g hG hS) η).symm
    have he2:actualCylinderEval ρ s V1 (actualPalmCylinderGenerator ρ p V g2) η=
      actualPalmFiniteLocalGenerator p S (fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) η:=by
      rw [←congrFun (actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p S V g2 (actualCylinderSquaredSupport ρ s V g) hS) η]
      change actualPalmFiniteLocalGenerator p S (actualCylinderEval ρ s V g2) η=_
      rw [show actualCylinderEval ρ s V g2=(fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) from funext (actualCylinderSquaredEval ρ s hs hχ V g)]
    let E:= (actualPalmBoundedEval η).comp actualPalmCylinderSupClosure.subtypeL
    change 0≤(E K).re
    unfold K
    rw [map_sub,map_sub,map_smul,map_sum]
    simp_rw [map_smul,map_sum]
    change 0≤(actualCylinderEval ρ s V1 (actualPalmCylinderGenerator ρ p V g2) η-
      (2:ℂ)*(star (F η)*actualCylinderEval ρ s V1 g1 η)-
      (∑i:Fin 4,(p i:ℂ)*(∑x∈T i,((‖F (actualPalmArrowUpdate (i,some x) η)-F η‖^2:ℝ):ℂ)))).re
    rw [he1,he2,Complex.sub_re,Complex.sub_re,sub_nonneg]
    simp only [Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re]
    norm_num [Complex.mul_re] at *
    have hcar:=actualPalmFiniteLocalCarreDuChamp p S F η
    norm_num [Complex.mul_re] at hcar
    rw [hcar]
    apply Finset.sum_le_sum;intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i)
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _=>sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have h:=actualPalmSupMeanPositive ρ hρ hρ1 K hK
  have hmean:actualPalmSupMean ρ hρ hρ1 H=0:=by
    unfold H
    rw [actualPalmSupMeanCylinder ρ hρ hρ1 V1 _ (actualPalmCylinderGeneratorSupport ρ p V g2 (actualCylinderSquaredSupport ρ s V g))]
    exact actualPalmGeneratorEmptyCoeffZero ρ hρ hρ1 p V g2 (actualCylinderSquaredSupport ρ s V g)
  have hpair:actualPalmSupMean ρ hρ hρ1 Hpair=
    inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG):=
    actualPalmSupLocalPairInner ρ hρ hρ1 V V1 g g1 hG hG1
  unfold K at h
  rw [map_sub,map_sub,map_smul,hmean,hpair] at h
  simp_rw [map_sum,map_smul] at h
  have hsum (i:Fin 4): actualPalmSupMean ρ hρ hρ1 (∑x∈T i,actualPalmSupNormSquare (D i x))=
      ∑x∈T i,actualPalmSupMean ρ hρ hρ1 (actualPalmSupNormSquare (D i x)):=map_sum _ _ _
  simp_rw [hsum,smul_eq_mul] at h
  change 0≤(0-(2:ℂ)*_-(∑i:Fin 4,(p i:ℂ)*∑x∈T i,actualPalmSupMean ρ hρ hρ1 (actualPalmSupNormSquare (D i x)))).re at h
  rw [Complex.sub_re,Complex.sub_re,Complex.zero_re] at h
  simp only [Complex.re_sum,Complex.re_ofReal_mul,actualPalmSupMeanNormSquare] at h
  norm_num [Complex.mul_re] at h
  linarith only [h]

#print axioms actualPalmActualPhysicalArrowEnergySum
end
end ASEPTwoPin
