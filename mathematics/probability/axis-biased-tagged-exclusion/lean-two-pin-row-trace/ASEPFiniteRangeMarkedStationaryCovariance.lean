import ASEPFiniteRangeKernelRealPairIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedEnvRealObs (D:Finset Site) (F:actualPalmCylinderSupClosure) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):ℝ:=
  (F.1 (asepFiniteRangeMarkedEnvRegularization D a t)).re

theorem asepFiniteRangeMarkedEnvRealObsMeasurable (D:Finset Site) (F:actualPalmCylinderSupClosure) (t:NNReal):
    Measurable (fun a=>asepFiniteRangeMarkedEnvRealObs D F a t):=
  Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable F).comp (asepFiniteRangeMarkedEnvRegularizationMeasurable D t))

theorem asepFiniteRangeMarkedEnvRealObsJointMeasurable (D:Finset Site) (F:actualPalmCylinderSupClosure):
    Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>asepFiniteRangeMarkedEnvRealObs D F z.1 z.2.toNNReal):=
  Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable F).comp
    ((asepFiniteRangeMarkedEnvRegularizationJointMeasurable D).comp (measurable_fst.prodMk (actualPalmMarkedRealTimeClampMeasurable.comp measurable_snd))))

theorem asepFiniteRangeMarkedEnvRealObsBound (D:Finset Site) (F:actualPalmCylinderSupClosure) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):
    |asepFiniteRangeMarkedEnvRealObs D F a t|≤‖F‖:=
  (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)

theorem asepFiniteRangeMarkedEnvRealObsCovarianceOrdered (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (F G:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0)
    (s t:NNReal) (hst:s<t):
    (∫a,asepFiniteRangeMarkedEnvRealObs D F a s*asepFiniteRangeMarkedEnvRealObs D G a t ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      (inner ℂ (actualPalmSupClosureL2Map ρ hρ hρ1 F)
        (asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp ((t:ℝ)-(s:ℝ)) (actualPalmSupClosureL2Map ρ hρ hρ1 G))).re:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let r:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedEnvRegularization D a s,asepFiniteRangeMarkedEnvRegularization D a t)
  let H:=fun z:ActualPalmConfig×ActualPalmConfig=>(F.1 z.1).re*(G.1 z.2).re
  have hr:Measurable r:=(asepFiniteRangeMarkedEnvRegularizationMeasurable D _).prodMk (asepFiniteRangeMarkedEnvRegularizationMeasurable D _)
  have hH:Measurable H:= (Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable F).comp measurable_fst)).mul
    (Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable G).comp measurable_snd))
  have hd:0≤(t:ℝ)-(s:ℝ):=sub_nonneg.mpr (by exact_mod_cast hst.le)
  let P:=asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp ((t:ℝ)-(s:ℝ)) hd
  change (∫a,H (r a) ∂μ)=_
  rw [←integral_map hr.aemeasurable hH.stronglyMeasurable.aestronglyMeasurable]
  unfold r
  rw [asepFiniteRangeMarkedEnvRegularizedPairLaw ρ hρ hρ1 D hD p hp s t hst]
  change (∫z:ActualPalmConfig×ActualPalmConfig,(F.1 z.1).re*(G.1 z.2).re ∂_)=_
  rw [asepFiniteRangeKernelRealPairIntegral]
  change (∫η,(F.1 η).re*((P G).1 η).re ∂actualPalmBernoulliMeasure ρ hρ hρ1)=_
  have he:∀η,(F.1 η).re*((P G).1 η).re=(star (F.1 η)*(P G).1 η).re:=by
    intro η
    rw [Complex.mul_re]
    change _=((starRingEnd ℂ) (F.1 η)).re*_ - ((starRingEnd ℂ) (F.1 η)).im*_
    rw [Complex.conj_re,Complex.conj_im,hF]
    ring
  simp_rw [he]
  rw [actualPalmSupBernoulliRealInner]
  change _=(inner ℂ (actualPalmSupClosureL2Map ρ hρ hρ1 F) (asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp ((t:ℝ)-(s:ℝ)) (actualPalmSupClosureL2Map ρ hρ hρ1 G))).re
  rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp _ hd,asepFiniteRangeHilbertSemigroupIntertwine]

#print axioms asepFiniteRangeMarkedEnvRealObsMeasurable
#print axioms asepFiniteRangeMarkedEnvRealObsJointMeasurable
#print axioms asepFiniteRangeMarkedEnvRealObsBound
#print axioms asepFiniteRangeMarkedEnvRealObsCovarianceOrdered
end
end ASEPTwoPin
