import ASEPFiniteRangeSymmetricDualRealCoreApprox
import ASEPActualPalmMarkedBracketFubiniBound
open scoped NNReal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

def asepFiniteRangeEnvObsAdditive (D:Finset Site) (F:actualPalmCylinderSupClosure) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  ∫v in 0..(t:ℝ),asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal

theorem asepFiniteRangeEnvObsAbsoluteMeanBound (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure) (δ:ℝ) (hδ:0<δ)
    (hN:‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖≤δ) (t:NNReal):
    (∫a,|asepFiniteRangeMarkedEnvRealObs D F a t| ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤δ:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let X:=fun a=>asepFiniteRangeMarkedEnvRealObs D F a t
  have hX:Measurable X:=asepFiniteRangeMarkedEnvRealObsMeasurable D F t
  have hI:Integrable (fun a=>|X a|) μ:=Integrable.of_bound (continuous_abs.measurable.comp hX).stronglyMeasurable.aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_abs];exact asepFiniteRangeMarkedEnvRealObsBound D F a t)
  have hSq:Integrable (fun a=>X a^2) μ:=Integrable.of_bound (hX.pow_const 2).stronglyMeasurable.aestronglyMeasurable (‖F‖^2)
    (Eventually.of_forall fun a=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (asepFiniteRangeMarkedEnvRealObsBound D F a t) 2)
  let Y:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>‖F.1 (asepFiniteRangeMarkedEnvRegularization D a t)‖^2
  have hY:Integrable Y μ:=Integrable.of_bound (((actualPalmSupObservableMeasurable F).comp (asepFiniteRangeMarkedEnvRegularizationMeasurable D t)).norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable (‖F‖^2)
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by simp) F.1 _) 2)
  have hYM:(∫a,Y a ∂μ)=‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖^2:=by
    unfold Y
    rw [←integral_map (asepFiniteRangeMarkedEnvRegularizationMeasurable D t).aemeasurable ((actualPalmSupObservableMeasurable F).norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable,
      asepFiniteRangeMarkedEnvRegularizedStationary ρ hρ hρ1 D hD p hp t,actualPalmSupBernoulliNormSquareIntegral]
  have hS:(∫a,X a^2 ∂μ)≤δ^2:=by
    apply (integral_mono hSq hY _).trans
    · rw [hYM]
      exact pow_le_pow_left₀ (norm_nonneg _) hN 2
    · intro a
      change X a^2≤‖F.1 (asepFiniteRangeMarkedEnvRegularization D a t)‖^2
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hA:(∫a,2*δ*|X a| ∂μ)≤∫a,X a^2+δ^2 ∂μ:=by
    apply integral_mono (hI.const_mul (2*δ)) (hSq.add (integrable_const _))
    intro a;change 2*δ*|X a|≤X a^2+δ^2;nlinarith [sq_nonneg (|X a|-δ),sq_abs (X a)]
  rw [integral_const_mul,integral_add hSq (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at hA
  change (∫a,|X a| ∂μ)≤δ
  nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hS)]

theorem asepFiniteRangeEnvObsCrudeMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure) (δ:ℝ) (hδ:0<δ)
    (hN:‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖≤δ) (T:NNReal) (ε:ℝ) (hε:0<ε):
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |asepFiniteRangeEnvObsAdditive D F t a| }≤
      ENNReal.ofReal ((T:ℝ)*δ/ε):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let X:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun v:ℝ=>|asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal|
  have hX:Measurable (Function.uncurry X):=continuous_abs.measurable.comp (asepFiniteRangeMarkedEnvRealObsJointMeasurable D F)
  let A:=fun a=>∫v in 0..(T:ℝ),X a v
  have hA:Measurable A:=by
    have hEq:A=(fun a=>∫v in Ioc 0 (T:ℝ),X a v):=by funext a;exact intervalIntegral.integral_of_le (show 0≤(T:ℝ) from T.2)
    rw [hEq]
    exact (StronglyMeasurable.integral_prod_right hX.stronglyMeasurable).measurable
  have hBound:∀a v,|X a v|≤‖F‖:=fun a v=>by unfold X;rw [abs_abs];exact asepFiniteRangeMarkedEnvRealObsBound D F a _
  have hI:∀a,∀s t:ℝ,IntervalIntegrable (X a) volume s t:=fun a s t=>(asepFiniteRangeEnvObsIntervalIntegrable D F a s t).abs
  have hAb:∀a,0≤A a∧A a≤‖F‖*(T:ℝ):=by
    intro a
    constructor
    · exact intervalIntegral.integral_nonneg T.2 fun _ _=>abs_nonneg _
    · have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(T:ℝ)) (C:=‖F‖) (f:=X a) fun v _=>by
        rw [Real.norm_eq_abs];exact hBound a v
      have H':|A a|≤‖F‖*(T:ℝ):=by simpa only [A,Real.norm_eq_abs,sub_zero,abs_of_nonneg (show 0≤(T:ℝ) from T.2)] using H
      exact (le_abs_self _).trans H'
  have hAI:Integrable A μ:=Integrable.of_bound hA.stronglyMeasurable.aestronglyMeasurable (‖F‖*(T:ℝ))
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (hAb a).1];exact (hAb a).2)
  have hmean:(∫a,A a ∂μ)≤(T:ℝ)*δ:=by
    have H:=actualPalmMarkedBoundedTimeFubini μ univ (T:ℝ) T.2 X hX ‖F‖ hBound
    rw [Measure.restrict_univ] at H
    change (∫a,A a ∂μ)=_ at H
    rw [H]
    have hb:∀v:ℝ,(∫a,X a v ∂μ)≤δ:=fun v=>asepFiniteRangeEnvObsAbsoluteMeanBound D hD ρ hρ hρ1 p hp hpos F δ hδ hN _
    have hM:Measurable (fun v:ℝ=>∫a,X a v ∂μ):=by
      have hY:Measurable (fun z:ℝ×(ASEPFiniteRangeMarkedRealTimePath D)=>X z.2 z.1):=hX.comp measurable_swap
      exact (StronglyMeasurable.integral_prod_right hY.stronglyMeasurable).measurable
    have hInt:IntervalIntegrable (fun v:ℝ=>∫a,X a v ∂μ) volume 0 T:=by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(T:ℝ) from T.2)]
      exact Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable ‖F‖ (Eventually.of_forall fun v=>by
        rw [Real.norm_eq_abs]
        apply abs_integral_le_integral_abs.trans
        exact (integral_mono_of_nonneg (Eventually.of_forall fun _=>abs_nonneg _) (integrable_const (μ:=μ) (‖F‖:ℝ)) (Eventually.of_forall fun a=>hBound a v)).trans_eq (by rw [integral_const,measureReal_univ_eq_one,one_smul]))
    have hle:=intervalIntegral.integral_mono_on (show 0≤(T:ℝ) from T.2) hInt intervalIntegrable_const (fun v _=>hb v)
    simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hle
  have hpath:∀a t,t≤T→|asepFiniteRangeEnvObsAdditive D F t a|≤A a:=by
    intro a t ht
    have H:=intervalIntegral.norm_integral_le_integral_norm (a:=0) (b:=(t:ℝ)) (μ:=volume) (f:=fun v=>asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal) t.2
    change |asepFiniteRangeEnvObsAdditive D F t a|≤A a
    apply (show |asepFiniteRangeEnvObsAdditive D F t a|≤∫v in 0..(t:ℝ),X a v from by simpa [asepFiniteRangeEnvObsAdditive,X,Real.norm_eq_abs] using H).trans
    have hle:(t:ℝ)≤(T:ℝ):=by exact_mod_cast ht
    have H2:=intervalIntegral.integral_add_adjacent_intervals (hI a 0 t) (hI a t T)
    change (∫v in 0..(t:ℝ),X a v)+(∫v in (t:ℝ)..(T:ℝ),X a v)=A a at H2
    have hpos':0≤∫v in (t:ℝ)..(T:ℝ),X a v:=intervalIntegral.integral_nonneg hle fun _ _=>abs_nonneg _
    linarith
  have hM:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun a=>(hAb a).1) hAI ε
  have hL:μ.real {a|ε≤A a}≤(T:ℝ)*δ/ε:=by
    apply (le_div_iff₀ hε).mpr
    linarith
  apply (measure_mono (show {a|∃t:NNReal,t≤T∧ε < |asepFiniteRangeEnvObsAdditive D F t a|}⊆{a|ε≤A a} from by
    intro a ha;obtain ⟨t,ht,h⟩:=ha;exact (h.trans_le (hpath a t ht)).le)).trans
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hL

#print axioms asepFiniteRangeEnvObsAbsoluteMeanBound
#print axioms asepFiniteRangeEnvObsCrudeMaximal
end
end ASEPTwoPin
