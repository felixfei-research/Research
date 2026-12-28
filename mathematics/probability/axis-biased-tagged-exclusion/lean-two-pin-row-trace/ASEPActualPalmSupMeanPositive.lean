import ASEPActualPalmSupMeanSquareIdentity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmSupMeanNormBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSupClosure):
    ‖actualPalmSupMean ρ hρ hρ1 F‖≤‖F‖:=
  (lp.norm_apply_le_norm (by norm_num) (actualPalmSupClosureL2Map ρ hρ hρ1 F) ∅).trans
    (actualPalmSupClosureL2MapContract ρ hρ hρ1 F)

theorem actualPalmSupMeanCylinderLower (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSubmodule) (c:ℝ)
    (hF:∀η,c≤((F:ActualPalmBoundedObservable) η).re):
    c≤(actualPalmSupMean ρ hρ hρ1 (actualPalmCylinderSupInclusion F)).re:=by
  obtain ⟨V,g,hG,he⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 F
  let s:=Real.sqrt (ρ*(1-ρ))
  have hEq:actualPalmCylinderSupInclusion F=actualPalmSupCylinderClosedVector ρ s V g:=by apply Subtype.ext;apply lp.ext;exact he
  rw [hEq,actualPalmSupMeanCylinder ρ hρ hρ1 V g hG,←actualPalmCylinderMeanWeight ρ hρ hρ1 V g hG,Complex.re_sum]
  have hh:∀a:({z:Site//z∈V}→Bool),((actualBernoulliProductWeight ρ a:ℂ)*
      actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (actualCylinderMaskExtend V a)).re=
      actualBernoulliProductWeight ρ a* (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (actualCylinderMaskExtend V a)).re:=by
    intro a;simp [Complex.mul_re]
  simp_rw [hh]
  have hs:∑a:({z:Site//z∈V}→Bool),actualBernoulliProductWeight ρ a=1:=by
    convert @actualPalmBernoulliWeightSum {z:Site//z∈V} (Finset.Subtype.fintype V) ρ using 1
    apply Finset.sum_congr
    · ext a;simp
    · intros;rfl
  calc
    c=∑a:({z:Site//z∈V}→Bool),actualBernoulliProductWeight ρ a*c:=by rw [←Finset.sum_mul,hs,one_mul]
    _≤_:=by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (actualPalmBernoulliWeightNonneg ρ hρ.le hρ1.le a)
      rw [←congrFun he]
      exact hF _

theorem actualPalmSupMeanPositive (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSupClosure)
    (hF:∀η,0≤((F:ActualPalmBoundedObservable) η).re):
    0≤(actualPalmSupMean ρ hρ hρ1 F).re:=by
  by_contra! hn
  let ε:=-(actualPalmSupMean ρ hρ hρ1 F).re/3
  have hε:0<ε:=by unfold ε;linarith
  obtain ⟨G,hFG⟩:=Metric.denseRange_iff.mp actualPalmCylinderSupInclusionDense F ε hε
  let G':=actualPalmCylinderSupInclusion G
  have hFG':‖F-G'‖<ε:=by simpa only [dist_eq_norm] using hFG
  have hG:∀η,-ε≤((G:ActualPalmBoundedObservable) η).re:=by
    intro η
    have h:=lp.norm_apply_le_norm (by simp) ((F-G':actualPalmCylinderSupClosure):ActualPalmBoundedObservable) η
    change ‖(F:ActualPalmBoundedObservable) η-(G:ActualPalmBoundedObservable) η‖≤‖F-G'‖ at h
    have hh:=Complex.abs_re_le_norm ((F:ActualPalmBoundedObservable) η-(G:ActualPalmBoundedObservable) η)
    rw [Complex.sub_re] at hh
    have h3:=le_abs_self (((F:ActualPalmBoundedObservable) η).re-((G:ActualPalmBoundedObservable) η).re)
    linarith [hF η]
  have hl:=actualPalmSupMeanCylinderLower ρ hρ hρ1 G (-ε) hG
  have h1:=actualPalmSupMeanNormBound ρ hρ hρ1 (F-G')
  rw [map_sub] at h1
  have h2:=Complex.abs_re_le_norm (actualPalmSupMean ρ hρ hρ1 F-actualPalmSupMean ρ hρ hρ1 G')
  rw [Complex.sub_re] at h2
  have h3:=neg_le_abs ((actualPalmSupMean ρ hρ hρ1 F).re-(actualPalmSupMean ρ hρ hρ1 G').re)
  change -ε≤(actualPalmSupMean ρ hρ hρ1 G').re at hl
  unfold ε at *
  linarith

#print axioms actualPalmSupMeanCylinderLower
#print axioms actualPalmSupMeanPositive
end
end ASEPTwoPin
