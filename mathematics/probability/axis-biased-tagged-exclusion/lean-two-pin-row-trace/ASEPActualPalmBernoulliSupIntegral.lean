import ASEPActualPalmBernoulliFiniteMarginal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmCylinderObservableMeasurable (F:actualPalmCylinderSubmodule):Measurable (fun η:Site→Bool=>F.1 η):=by
  obtain ⟨V,hV⟩:=F.2
  let g:=fun a:({x:Site//x∈V}→Bool)=>F.1 (actualCylinderMaskExtend V a)
  have H:(fun η:Site→Bool=>F.1 η)=g∘actualPalmFiniteRestriction V:=by
    funext η
    exact hV η _ (fun x hx=>by simp [actualPalmFiniteRestriction,actualCylinderMaskExtend,hx])
  rw [H]
  exact (Measurable.of_discrete (f:=g)).comp (actualPalmFiniteRestrictionMeasurable V)

theorem actualPalmCylinderObservableIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSubmodule):
    (∫η,F.1 η ∂actualPalmBernoulliMeasure ρ hρ hρ1)=actualPalmSupMean ρ hρ hρ1 (actualPalmCylinderSupInclusion F):=by
  obtain ⟨V,g,hg,he⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 F
  have H:actualPalmCylinderSupInclusion F=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g:=by
    apply Subtype.ext;apply lp.ext;exact he
  rw [H,actualPalmSupMeanCylinder ρ hρ hρ1 _ _ hg]
  change (∫η,F.1 η ∂actualPalmBernoulliMeasure ρ hρ hρ1)=g ∅
  simp_rw [show ∀η,F.1 η=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η from congrFun he]
  exact actualPalmBernoulliCylinderIntegral ρ hρ hρ1 V g hg

theorem actualPalmSupApproxSeq (F:actualPalmCylinderSupClosure):
    ∃G:ℕ→actualPalmCylinderSubmodule,Tendsto (fun n=>actualPalmCylinderSupInclusion (G n)) atTop (𝓝 F):=by
  have H:∀n:ℕ,∃G:actualPalmCylinderSubmodule,dist F (actualPalmCylinderSupInclusion G)<((n:ℝ)+1)⁻¹:=
    fun n=>Metric.denseRange_iff.mp actualPalmCylinderSupInclusionDense F _ (by positivity)
  choose G hG using H
  refine ⟨G,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  have hl:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hl (Iio_mem_nhds hε))
  refine ⟨N,fun n hn=>?_⟩
  rw [dist_comm]
  exact (hG n).trans (hN n hn)

theorem actualPalmSupObservableMeasurable (F:actualPalmCylinderSupClosure):Measurable (fun η:Site→Bool=>F.1 η):=by
  obtain ⟨G,hG⟩:=actualPalmSupApproxSeq F
  apply measurable_of_tendsto_metrizable (fun n=>actualPalmCylinderObservableMeasurable (G n))
  apply tendsto_pi_nhds.mpr
  intro η
  let E:actualPalmCylinderSupClosure→L[ℂ]ℂ:=(actualPalmBoundedEval η).comp actualPalmCylinderSupClosure.subtypeL
  exact (E.continuous.tendsto F).comp hG

theorem actualPalmSupObservableIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSupClosure):
    (∫η,F.1 η ∂actualPalmBernoulliMeasure ρ hρ hρ1)=actualPalmSupMean ρ hρ hρ1 F:=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  obtain ⟨G,hG⟩:=actualPalmSupApproxSeq F
  let Q:=fun n=>actualPalmCylinderSupInclusion (G n)
  let E:=fun η:Site→Bool=>(actualPalmBoundedEval η).comp actualPalmCylinderSupClosure.subtypeL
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
  have hMean:Tendsto (fun n=>∫η,(Q n).1 η ∂μ) atTop (𝓝 (actualPalmSupMean ρ hρ hρ1 F)):=by
    apply ((actualPalmSupMean ρ hρ hρ1).continuous.tendsto F |>.comp hG).congr
    intro n
    exact (actualPalmCylinderObservableIntegral ρ hρ hρ1 (G n)).symm
  exact tendsto_nhds_unique hInt hMean

theorem actualPalmBernoulliSemigroupInvariant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    (∫η,(actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht F).1 η ∂actualPalmBernoulliMeasure ρ hρ hρ1)=
    ∫η,F.1 η ∂actualPalmBernoulliMeasure ρ hρ hρ1:=by
  rw [actualPalmSupObservableIntegral,actualPalmSupObservableIntegral]
  exact actualPalmSupMeanInvariant ρ hρ hρ1 p hp t ht F
#print axioms actualPalmCylinderObservableMeasurable
#print axioms actualPalmCylinderObservableIntegral
#print axioms actualPalmSupApproxSeq
#print axioms actualPalmSupObservableMeasurable
#print axioms actualPalmSupObservableIntegral
#print axioms actualPalmBernoulliSemigroupInvariant
end
end ASEPTwoPin
