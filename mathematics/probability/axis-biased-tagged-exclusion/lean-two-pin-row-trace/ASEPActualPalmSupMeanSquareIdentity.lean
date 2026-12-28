import ASEPActualPalmSupNormSquare
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCylinderMeanWeight (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    (∑a:({z:Site//z∈V}→Bool),(actualBernoulliProductWeight ρ a:ℂ)*
      actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (actualCylinderMaskExtend V a))=g ∅:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  have h:=actualCylinderPhysicalInnerExact ρ s hs hχ V actualPalmUnitCoeff g hG
  unfold actualCylinderPhysicalInner actualCylinderCoefficientInner at h
  simp_rw [←actualCylinderEvalEnlarge ρ s ∅ V (Finset.empty_subset _) actualPalmUnitCoeff actualPalmUnitCoeffSupport,
    actualPalmUnitCoeffEval,star_one,mul_one] at h
  rw [tsum_eq_single ∅] at h
  · simpa [actualPalmUnitCoeff] using h
  · intro B hB
    simp [actualPalmUnitCoeff,hB]

theorem actualPalmSupMeanCylinderNormSquare (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSubmodule):
    (actualPalmSupMean ρ hρ hρ1 (actualPalmSupNormSquare (actualPalmCylinderSupInclusion F))).re=
      ‖actualPalmSupClosureL2Map ρ hρ hρ1 (actualPalmCylinderSupInclusion F)‖^2:=by
  obtain ⟨V,g,hG,he⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 F
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  have hF:actualPalmCylinderSupInclusion F=actualPalmSupCylinderClosedVector ρ s V g:=by apply Subtype.ext; apply lp.ext;exact he
  have hsq:actualPalmSupNormSquare (actualPalmCylinderSupInclusion F)=
      actualPalmSupCylinderClosedVector ρ s V (actualCylinderSquaredCoefficient ρ s V g):=by
    apply Subtype.ext
    apply lp.ext
    funext η
    change ((‖(F:ActualPalmBoundedObservable) η‖^2:ℝ):ℂ)=actualCylinderEval ρ s V (actualCylinderSquaredCoefficient ρ s V g) η
    rw [congrFun he η,actualCylinderSquaredEval ρ s hs hχ V g η]
  rw [hsq,actualPalmSupMeanCylinder ρ hρ hρ1 V _ (actualCylinderSquaredSupport ρ s V g),hF,
    actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hG]
  rw [←actualPalmCylinderMeanWeight ρ hρ hρ1 V _ (actualCylinderSquaredSupport ρ s V g)]
  have hh:=actualCylinderPhysicalInnerExact ρ s hs hχ V g g hG
  have hh2:=congrArg Complex.re hh
  rw [←actualPalmCylinderLpInner V V g g hG hG,inner_self_eq_norm_sq_to_K,←RCLike.ofReal_pow] at hh2
  change _=‖actualPalmCylinderLp V g hG‖^2 at hh2
  rw [←hh2]
  unfold actualCylinderPhysicalInner
  rw [Complex.re_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  change ((actualBernoulliProductWeight ρ a:ℂ)*actualCylinderEval ρ s V (actualCylinderSquaredCoefficient ρ s V g) (actualCylinderMaskExtend V a)).re=_
  rw [actualCylinderSquaredEval ρ s hs hχ V g]
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem actualPalmSupMeanNormSquare (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSupClosure):
    (actualPalmSupMean ρ hρ hρ1 (actualPalmSupNormSquare F)).re=‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖^2:=by
  refine actualPalmCylinderSupInclusionDense.induction_on (p:=fun G=>(actualPalmSupMean ρ hρ hρ1
    (actualPalmSupNormSquare G)).re=‖actualPalmSupClosureL2Map ρ hρ hρ1 G‖^2) F ?_ ?_
  · exact isClosed_eq (Complex.continuous_re.comp ((actualPalmSupMean ρ hρ hρ1).continuous.comp actualPalmSupNormSquareContinuous))
      ((actualPalmSupClosureL2Map ρ hρ hρ1).continuous.norm.pow 2)
  · exact actualPalmSupMeanCylinderNormSquare ρ hρ hρ1

#print axioms actualPalmCylinderMeanWeight
#print axioms actualPalmSupMeanNormSquare
end
end ASEPTwoPin
