import ASEPFiniteRangeSupArrowDifference
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1500000
theorem asepFiniteRangeActualPhysicalArrowEnergyExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (Z:Finset Site) (hZ:∀z∈Z,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (T:Site→Finset Site) (hT:∀i∈Z,actualPalmBulkAffectedSites V i⊆T i):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let D:=fun (i:Site) (x:Option Site)=>asepFiniteRangeSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,x)
    (∑i∈Z,p i*((∑x∈T i,‖actualPalmSupClosureL2Map ρ hρ hρ1 (D i (some x))‖^2)+‖actualPalmSupClosureL2Map ρ hρ hρ1 (D i none)‖^2))=
      -2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ Z p V g hG)).re:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let g1:=asepFiniteRangeCylinderGenerator ρ Z p V g
  let V1:=asepFiniteRangeCylinderSupport Z V
  let hG1:=asepFiniteRangeCylinderGeneratorSupport ρ Z p V g hG
  let g2:=actualCylinderSquaredCoefficient ρ s V g
  let H:=actualPalmSupCylinderClosedVector ρ s V1 (asepFiniteRangeCylinderGenerator ρ Z p V g2)
  let Hpair:=actualPalmSupLocalPair V V1 F (actualCylinderEval ρ s V1 g1)
     (actualPalmCylinderEvalObservableSupport ρ s V g) (actualPalmCylinderEvalObservableSupport ρ s V1 g1) _ _
     (actualPalmCylinderUniformBoundEval ρ s V g) (actualPalmCylinderUniformBoundEval ρ s V1 g1)
  let D:=fun (i:Site) (x:Option Site)=>asepFiniteRangeSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,x)
  let K:=H-(2:ℂ) • Hpair-(∑i∈Z,(p i:ℂ) • ((∑x∈T i,actualPalmSupNormSquare (D i (some x)))+actualPalmSupNormSquare (D i none)))
  let S:=T
  have hS:∀j∈Z,actualPalmBulkAffectedSites V j⊆S j:=hT
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  have hK:∀η,((K:ActualPalmBoundedObservable) η).re=0:=by
    intro η
    have he1:actualCylinderEval ρ s V1 g1 η=asepFiniteRangeFiniteLocalGenerator Z p S F η:=
      (congrFun (asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 Z p S V g hG hS) η).symm
    have he2:actualCylinderEval ρ s V1 (asepFiniteRangeCylinderGenerator ρ Z p V g2) η=
      asepFiniteRangeFiniteLocalGenerator Z p S (fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) η:=by
      rw [←congrFun (asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 Z p S V g2 (actualCylinderSquaredSupport ρ s V g) hS) η]
      change asepFiniteRangeFiniteLocalGenerator Z p S (actualCylinderEval ρ s V g2) η=_
      rw [show actualCylinderEval ρ s V g2=(fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) from funext (actualCylinderSquaredEval ρ s hs hχ V g)]
    let E:= (actualPalmBoundedEval η).comp actualPalmCylinderSupClosure.subtypeL
    change (E K).re=0
    unfold K
    rw [map_sub,map_sub,map_smul,map_sum]
    simp_rw [map_smul,map_add,map_sum]
    change (actualCylinderEval ρ s V1 (asepFiniteRangeCylinderGenerator ρ Z p V g2) η-
      (2:ℂ)*(star (F η)*actualCylinderEval ρ s V1 g1 η)-
      (∑i∈Z,(p i:ℂ)*((∑x∈T i,((‖F (asepFiniteRangeArrowUpdate (i,some x) η)-F η‖^2:ℝ):ℂ))+((‖F (asepFiniteRangeArrowUpdate (i,none) η)-F η‖^2:ℝ):ℂ)))).re=0
    rw [he1,he2,Complex.sub_re,Complex.sub_re]
    simp only [Complex.re_sum,Complex.re_ofReal_mul,Complex.add_re,Complex.ofReal_re]
    norm_num [Complex.mul_re] at *
    have hcar:=asepFiniteRangeFiniteLocalCarreDuChamp Z p S F η
    norm_num [Complex.mul_re] at hcar
    rw [hcar]
    exact sub_self _
  have h:=actualPalmSupMeanPositive ρ hρ hρ1 K (fun η=>le_of_eq (hK η).symm)
  have hneg:=actualPalmSupMeanPositive ρ hρ hρ1 (-K) (fun η=>by
    change 0≤-((K:ActualPalmBoundedObservable) η).re
    rw [hK,neg_zero])
  rw [map_neg,Complex.neg_re,neg_nonneg] at hneg
  have hzero:(actualPalmSupMean ρ hρ hρ1 K).re=0:=le_antisymm hneg h
  have hmean:actualPalmSupMean ρ hρ hρ1 H=0:=by
    unfold H
    rw [actualPalmSupMeanCylinder ρ hρ hρ1 V1 _ (asepFiniteRangeCylinderGeneratorSupport ρ Z p V g2 (actualCylinderSquaredSupport ρ s V g))]
    exact asepFiniteRangeGeneratorEmptyZero ρ Z hZ p V g2 (actualCylinderSquaredSupport ρ s V g)
  have hpair:actualPalmSupMean ρ hρ hρ1 Hpair=
    inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ Z p V g hG):=
    actualPalmSupLocalPairInner ρ hρ hρ1 V V1 g g1 hG hG1
  unfold K at hzero
  simp only [map_sub,map_smul,map_sum,map_add,hmean,hpair,smul_eq_mul] at hzero
  change (0-(2:ℂ)*_-(∑i∈Z,(p i:ℂ)*((∑x∈T i,actualPalmSupMean ρ hρ hρ1 (actualPalmSupNormSquare (D i (some x))))+
    actualPalmSupMean ρ hρ hρ1 (actualPalmSupNormSquare (D i none))))).re=0 at hzero
  simp only [Complex.sub_re,Complex.zero_re,Complex.re_sum,Complex.re_ofReal_mul,Complex.add_re,actualPalmSupMeanNormSquare] at hzero
  norm_num [Complex.mul_re] at hzero
  linarith only [hzero]

#print axioms asepFiniteRangeActualPhysicalArrowEnergyExact
end
end ASEPTwoPin
