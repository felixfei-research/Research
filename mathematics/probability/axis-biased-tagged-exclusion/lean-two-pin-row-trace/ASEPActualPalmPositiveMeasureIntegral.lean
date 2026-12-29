import ASEPActualPalmPositiveFunctionalMeasure
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

theorem actualPalmPositiveIndicatorReal (M:actualPalmCylinderSupClosure→L[ℂ]ℂ)
    (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re)
    (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    (M (actualPalmCylinderIndicator s hs)).im=0:=by
  let F:=actualPalmCylinderIndicator s hs
  have hplus:=hM (Complex.I • F) (by intro η;rw [Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply];unfold F;rw [actualPalmCylinderIndicatorApply];by_cases h:η∈s <;> simp [h])
  have hminus:=hM ((-Complex.I) • F) (by intro η;rw [Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply];unfold F;rw [actualPalmCylinderIndicatorApply];by_cases h:η∈s <;> simp [h])
  rw [map_smul,smul_eq_mul,Complex.mul_re] at hplus hminus
  simp at hplus hminus
  change (M F).im=0
  linarith

theorem actualPalmPositiveMeasureIndicatorIntegral (M:actualPalmCylinderSupClosure→L[ℂ]ℂ)
    (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re)
    (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    (∫η,(actualPalmCylinderIndicator s hs).1 η ∂actualPalmPositiveMeasure M hM)=M (actualPalmCylinderIndicator s hs):=by
  let μ:=actualPalmPositiveMeasure M hM
  let F:=actualPalmCylinderIndicator s hs
  have he:(fun η=>F.1 η)=s.indicator (fun _=>(1:ℂ)):=by funext η;rw [actualPalmCylinderIndicatorApply];by_cases h:η∈s <;> simp [Set.indicator,h]
  rw [he,integral_indicator (actualPalmCylinderSetMeasurable hs),integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  change ((μ s).toReal:ℝ) • (1:ℂ)=M F
  rw [show μ s=actualPalmPositiveContent M s from actualPalmPositiveMeasureCylinder M hM s hs]
  unfold actualPalmPositiveContent
  rw [dif_pos hs,ENNReal.toReal_ofReal (actualPalmPositiveContentNonnegMean M hM s hs),Complex.real_smul,mul_one]
  apply Complex.ext
  · simp [F]
  · simpa [F] using (actualPalmPositiveIndicatorReal M hM s hs).symm

theorem actualPalmPositiveCylinderIntegral (M:actualPalmCylinderSupClosure→L[ℂ]ℂ)
    (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re)
    (h1:(M (actualPalmCylinderIndicator univ ⟨∅,fun _ _ _=>Iff.rfl⟩)).re=1)
    (F:actualPalmCylinderSubmodule):
    (∫η,F.1 η ∂actualPalmPositiveMeasure M hM)=M (actualPalmCylinderSupInclusion F):=by
  let μ:=actualPalmPositiveMeasure M hM
  haveI:IsProbabilityMeasure μ:=actualPalmPositiveMeasureProbability M hM h1
  obtain ⟨V,hV⟩:=F.2
  let S:=fun a:({x:Site//x∈V}→Bool)=>{η:Site→Bool|actualPalmFiniteRestriction V η=a}
  have hS:∀a,ActualPalmCylinderSet (S a):=by
    intro a;refine ⟨V,fun η ξ h=>?_⟩
    have he:actualPalmFiniteRestriction V η=actualPalmFiniteRestriction V ξ:=by funext x;exact h x x.2
    change (actualPalmFiniteRestriction V η=a↔actualPalmFiniteRestriction V ξ=a);rw [he]
  let H:=fun a=>F.1 (actualCylinderMaskExtend V a)
  let I:=fun a=>actualPalmCylinderIndicator (S a) (hS a)
  have hEq:actualPalmCylinderSupInclusion F=∑a,H a • I a:=by
    apply Subtype.ext;apply lp.ext;funext η
    change F.1 η=((∑a,H a • I a:actualPalmCylinderSupClosure).1) η
    rw [Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply]
    simp_rw [Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply]
    unfold I
    simp_rw [actualPalmCylinderIndicatorApply]
    have hx:∀a,η∈S a↔actualPalmFiniteRestriction V η=a:=fun a=>Iff.rfl
    simp_rw [hx]
    rw [Finset.sum_eq_single (actualPalmFiniteRestriction V η)]
    · simp only [if_true,smul_eq_mul,mul_one]
      exact hV η _ (fun x hx=>by simp [H,actualPalmFiniteRestriction,actualCylinderMaskExtend,hx])
    · intro b _ hb;simp [Ne.symm hb]
    · simp
  have hIn:∀a,Integrable (fun η=> (I a).1 η) μ:=fun a=>Integrable.of_bound
    (actualPalmSupObservableMeasurable (I a)).stronglyMeasurable.aestronglyMeasurable ‖I a‖ (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) (I a).1 η)
  have he:∀η,F.1 η=∑a,H a*(I a).1 η:=by
    intro η
    have h:=congrArg (fun Q:actualPalmCylinderSupClosure=>Q.1 η) hEq
    change F.1 η=((∑a,H a • I a:actualPalmCylinderSupClosure).1) η at h
    rw [Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply] at h
    simpa [Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] using h
  simp_rw [he]
  rw [integral_finset_sum _ (fun a _=>(hIn a).const_mul (H a)),hEq,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul,map_smul,smul_eq_mul]
  exact congrArg (fun x=>H a*x) (actualPalmPositiveMeasureIndicatorIntegral M hM (S a) (hS a))

theorem actualPalmPositiveSupIntegral (M:actualPalmCylinderSupClosure→L[ℂ]ℂ)
    (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re)
    (h1:(M (actualPalmCylinderIndicator univ ⟨∅,fun _ _ _=>Iff.rfl⟩)).re=1)
    (F:actualPalmCylinderSupClosure):
    (∫η,F.1 η ∂actualPalmPositiveMeasure M hM)=M F:=by
  let μ:=actualPalmPositiveMeasure M hM
  haveI:IsProbabilityMeasure μ:=actualPalmPositiveMeasureProbability M hM h1
  obtain ⟨G,hG⟩:=actualPalmSupApproxSeq F
  let Q:=fun n=>actualPalmCylinderSupInclusion (G n)
  have hmeas:∀n,Measurable (fun η:Site→Bool=>(Q n).1 η):=fun n=>actualPalmCylinderObservableMeasurable (G n)
  have hFin:Integrable (fun η:Site→Bool=>F.1 η) μ:=Integrable.of_bound
    (actualPalmSupObservableMeasurable F).stronglyMeasurable.aestronglyMeasurable ‖F‖ (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) F.1 η)
  have hQin:∀n,Integrable (fun η:Site→Bool=>(Q n).1 η) μ:=fun n=>Integrable.of_bound
    (hmeas n).stronglyMeasurable.aestronglyMeasurable ‖Q n‖ (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) (Q n).1 η)
  have hInt:Tendsto (fun n=>∫η,(Q n).1 η ∂μ) atTop (𝓝 (∫η,F.1 η ∂μ)):=by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hG ε hε
    refine ⟨N,fun n hn=>?_⟩
    rw [dist_eq_norm,←integral_sub (hQin n) hFin]
    have H:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun η=>(Q n).1 η-F.1 η) (C:=‖Q n-F‖)
      (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) (Q n-F:actualPalmCylinderSupClosure).1 η)
    rw [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] at H
    have hdist:=hN n hn
    change dist (Q n) F<ε at hdist
    rw [dist_eq_norm] at hdist
    exact H.trans_lt hdist
  have hMean:Tendsto (fun n=>∫η,(Q n).1 η ∂μ) atTop (𝓝 (M F)):=by
    apply (M.continuous.tendsto F |>.comp hG).congr
    intro n
    exact (actualPalmPositiveCylinderIntegral M hM h1 (G n)).symm
  exact tendsto_nhds_unique hInt hMean
#print axioms actualPalmPositiveIndicatorReal
#print axioms actualPalmPositiveMeasureIndicatorIntegral
#print axioms actualPalmPositiveCylinderIntegral
#print axioms actualPalmPositiveSupIntegral
end
end ASEPTwoPin
