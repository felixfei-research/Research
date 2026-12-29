import ASEPFiniteRangeMarkedEnvironmentKernel
import ASEPActualPalmKernelRealPairIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeKernelSupRealIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (η:ActualPalmConfig) (F:actualPalmCylinderSupClosure):
    (∫ξ,(F.1 ξ).re ∂asepFiniteRangeEnvironmentTransition D p hp t ht η)=
      ((asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht F).1 η).re:=by
  let u:ASEPFiniteRangeMarkedState D:=(η,fun _=>0)
  let μ:=asepFiniteRangeMarkedTransitionMeasure D p hp t ht u
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedTransitionProbability D p hp t ht u
  let G:=asepFiniteRangeMarkedSlice D univ F
  have hG:∀z:ASEPFiniteRangeMarkedState D,G.1 z=F.1 z.1:=by
    intro z
    change asepFiniteRangeMarkedSliceBounded D univ F.1 z=_
    rw [asepFiniteRangeMarkedSliceBoundedApply]
    simp
  change (∫ξ,(F.1 ξ).re ∂Measure.map Prod.fst μ)=_
  have hm:Measurable (fun ξ:ActualPalmConfig=>(F.1 ξ).re):=Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F)
  rw [integral_map measurable_fst.aemeasurable hm.stronglyMeasurable.aestronglyMeasurable]
  simp_rw [←hG]
  have hI:Integrable (fun z=>G.1 z) μ:=Integrable.of_bound (asepFiniteRangeMarkedSupObservableMeasurable D G).stronglyMeasurable.aestronglyMeasurable ‖G‖
    (Eventually.of_forall fun z=>lp.norm_apply_le_norm (by simp) G.1 z)
  change (∫z,Complex.reCLM (G.1 z) ∂μ)=_
  rw [Complex.reCLM.integral_comp_comm hI,asepFiniteRangeMarkedTransitionSupIntegral D p hp t ht u G]
  change Complex.reCLM ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedSlice D univ F)).1 u)=_
  rw [asepFiniteRangeMarkedInfiniteEnvironment ρ hρ hρ1 D p hp t ht]
  rfl

theorem asepFiniteRangeKernelRealPairIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F G:actualPalmCylinderSupClosure):
    (∫z:ActualPalmConfig×ActualPalmConfig,(F.1 z.1).re*(G.1 z.2).re ∂
      (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (asepFiniteRangeEnvironmentKernel D p hp t ht))=
    ∫η,(F.1 η).re*((asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht G).1 η).re ∂actualPalmBernoulliMeasure ρ hρ hρ1:=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  let K:=asepFiniteRangeEnvironmentKernel D p hp t ht
  let P:=asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  haveI:IsMarkovKernel K:=inferInstance
  haveI:IsProbabilityMeasure (μ.compProd K):=inferInstance
  let A:=fun η:ActualPalmConfig=>(F.1 η).re
  let B:=fun ξ:ActualPalmConfig=>(G.1 ξ).re
  let Q:=fun η:ActualPalmConfig=>((P G).1 η).re
  let C:=‖F‖*‖G‖
  have hC:0≤C:=by positivity
  have hA:Measurable A:=Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F)
  have hB:Measurable B:=Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable G)
  have hQ:Measurable Q:=Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable (P G))
  have hAB:∀η ξ,|A η*B ξ|≤C:=fun η ξ=>by
    rw [abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 η))
      ((Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 ξ)) (abs_nonneg _) (norm_nonneg _)
  have hAD:∀η,|A η*Q η|≤C:=fun η=>by
    rw [abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 η))
      (((Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) (P G).1 η)).trans (asepFiniteRangeInfiniteSupStepContract ρ hρ hρ1 D p hp t ht G))
      (abs_nonneg _) (norm_nonneg _)
  let L:=fun z:ActualPalmConfig×ActualPalmConfig=>A z.1*B z.2
  let R:=fun η:ActualPalmConfig=>A η*Q η
  have hL:Integrable L (μ.compProd K):=Integrable.of_bound ((hA.comp measurable_fst).mul (hB.comp measurable_snd)).stronglyMeasurable.aestronglyMeasurable C
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hAB _ _)
  have hR:Integrable R μ:=Integrable.of_bound (hA.mul hQ).stronglyMeasurable.aestronglyMeasurable C
    (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs];exact hAD _)
  have hnL:∀z,0≤C+L z:=fun z=>by linarith [neg_abs_le (L z),hAB z.1 z.2]
  have hnR:∀η,0≤C+R η:=fun η=>by linarith [neg_abs_le (R η),hAD η]
  have hIL:Integrable (fun z=>C+L z) (μ.compProd K):=(integrable_const C).add hL
  have hIR:Integrable (fun η=>C+R η) μ:=(integrable_const C).add hR
  have he:∀η,(∫⁻ξ,ENNReal.ofReal (C+A η*B ξ) ∂K η)=ENNReal.ofReal (C+R η):=by
    intro η
    haveI:IsProbabilityMeasure (K η):=inferInstance
    have hBi:Integrable B (K η):=actualPalmSupRealIntegrable _ G
    have hI:Integrable (fun ξ=>C+A η*B ξ) (K η):=(integrable_const C).add (hBi.const_mul (A η))
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun ξ=>hnL (η,ξ)),integral_add (integrable_const C) (hBi.const_mul (A η)),integral_const_mul]
    rw [integral_const,measureReal_univ_eq_one,one_smul]
    have hE:∫ξ,B ξ ∂K η=Q η:=asepFiniteRangeKernelSupRealIntegral ρ hρ hρ1 D p hp t ht η G
    change ENNReal.ofReal (C+∫ξ,A η*B ξ ∂K η)=ENNReal.ofReal (C+R η)
    rw [integral_const_mul (A η) B,hE]
  have HH:ENNReal.ofReal (∫z,C+L z ∂μ.compProd K)=ENNReal.ofReal (∫η,C+R η ∂μ):=by
    rw [ofReal_integral_eq_lintegral_ofReal hIL (Eventually.of_forall hnL),ofReal_integral_eq_lintegral_ofReal hIR (Eventually.of_forall hnR)]
    have hMeas:Measurable (fun z:ActualPalmConfig×ActualPalmConfig=>ENNReal.ofReal (C+L z)):=ENNReal.measurable_ofReal.comp (measurable_const.add ((hA.comp measurable_fst).mul (hB.comp measurable_snd)))
    rw [Measure.lintegral_compProd (μ:=μ) (κ:=K) hMeas]
    exact lintegral_congr he
  have hL0:0≤∫z,C+L z ∂μ.compProd K:=integral_nonneg hnL
  have hR0:0≤∫η,C+R η ∂μ:=integral_nonneg hnR
  have Hreal: (∫z,C+L z ∂μ.compProd K)=∫η,C+R η ∂μ:=by
    simpa only [ENNReal.toReal_ofReal hL0,ENNReal.toReal_ofReal hR0] using congrArg ENNReal.toReal HH
  rw [integral_add (integrable_const C) hL,integral_add (integrable_const C) hR,integral_const,integral_const,measureReal_univ_eq_one,measureReal_univ_eq_one,one_smul] at Hreal
  exact add_left_cancel Hreal

#print axioms asepFiniteRangeKernelSupRealIntegral
#print axioms asepFiniteRangeKernelRealPairIntegral
end
end ASEPTwoPin
