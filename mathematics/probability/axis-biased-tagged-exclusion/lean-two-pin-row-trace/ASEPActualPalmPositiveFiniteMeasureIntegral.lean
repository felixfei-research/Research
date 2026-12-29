import ASEPActualPalmMarkedSliceRestriction
import ASEPActualPalmMarkedTransitionProbability
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

theorem actualPalmPositiveFiniteCylinderIntegral (M:actualPalmCylinderSupClosure→L[ℂ]ℂ)
    (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re)
    (F:actualPalmCylinderSubmodule):
    (∫η,F.1 η ∂actualPalmPositiveMeasure M hM)=M (actualPalmCylinderSupInclusion F):=by
  let μ:=actualPalmPositiveMeasure M hM
  haveI:IsFiniteMeasure μ:=⟨by
    rw [actualPalmPositiveMeasureCylinder M hM univ ⟨∅,fun _ _ _=>Iff.rfl⟩]
    unfold actualPalmPositiveContent
    rw [dif_pos (show ActualPalmCylinderSet (univ:Set ActualPalmConfig) from ⟨∅,fun _ _ _=>Iff.rfl⟩)]
    exact ENNReal.ofReal_lt_top⟩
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

theorem actualPalmPositiveFiniteSupIntegral (M:actualPalmCylinderSupClosure→L[ℂ]ℂ)
    (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re)
    (F:actualPalmCylinderSupClosure):
    (∫η,F.1 η ∂actualPalmPositiveMeasure M hM)=M F:=by
  let μ:=actualPalmPositiveMeasure M hM
  haveI:IsFiniteMeasure μ:=⟨by
    rw [actualPalmPositiveMeasureCylinder M hM univ ⟨∅,fun _ _ _=>Iff.rfl⟩]
    unfold actualPalmPositiveContent
    rw [dif_pos (show ActualPalmCylinderSet (univ:Set ActualPalmConfig) from ⟨∅,fun _ _ _=>Iff.rfl⟩)]
    exact ENNReal.ofReal_lt_top⟩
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
    let C:=μ.real univ
    have hC:0≤C:=ENNReal.toReal_nonneg
    have hδ:0<ε/(C+1):=div_pos hε (by linarith)
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hG (ε/(C+1)) hδ
    refine ⟨N,fun n hn=>?_⟩
    rw [dist_eq_norm,←integral_sub (hQin n) hFin]
    have H:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun η=>(Q n).1 η-F.1 η) (C:=‖Q n-F‖)
      (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) (Q n-F:actualPalmCylinderSupClosure).1 η)

    have hdist:=hN n hn
    change dist (Q n) F<ε/(C+1) at hdist
    rw [dist_eq_norm] at hdist
    apply H.trans_lt
    change ‖Q n-F‖*C<ε
    have hD:‖Q n-F‖*(C+1)<ε:=(lt_div_iff₀ (by linarith)).mp hdist
    exact (mul_le_mul_of_nonneg_left (by linarith:C≤C+1) (norm_nonneg _)).trans_lt hD
  have hMean:Tendsto (fun n=>∫η,(Q n).1 η ∂μ) atTop (𝓝 (M F)):=by
    apply (M.continuous.tendsto F |>.comp hG).congr
    intro n
    exact (actualPalmPositiveFiniteCylinderIntegral M hM (G n)).symm
  exact tendsto_nhds_unique hInt hMean
#print axioms actualPalmPositiveFiniteCylinderIntegral
#print axioms actualPalmPositiveFiniteSupIntegral
end
end ASEPTwoPin
