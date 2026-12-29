import ASEPActualPalmKernelRealPairIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedEnvRealObs (F:actualPalmCylinderSupClosure) (a:ActualPalmMarkedRealTimePath) (t:NNReal):ℝ:=
  (F.1 (actualPalmMarkedEnvRegularization a t)).re

theorem actualPalmMarkedEnvRealObsMeasurable (F:actualPalmCylinderSupClosure) (t:NNReal):
    Measurable (fun a=>actualPalmMarkedEnvRealObs F a t):=
  Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable F).comp (actualPalmMarkedEnvRegularizationMeasurable t))

theorem actualPalmMarkedEnvRealObsJointMeasurable (F:actualPalmCylinderSupClosure):
    Measurable (fun z:ActualPalmMarkedRealTimePath×ℝ=>actualPalmMarkedEnvRealObs F z.1 z.2.toNNReal):=
  Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable F).comp
    (actualPalmMarkedEnvRegularizationJointMeasurable.comp (measurable_fst.prodMk (actualPalmMarkedRealTimeClampMeasurable.comp measurable_snd))))

theorem actualPalmMarkedEnvRealObsBound (F:actualPalmCylinderSupClosure) (a:ActualPalmMarkedRealTimePath) (t:NNReal):
    |actualPalmMarkedEnvRealObs F a t|≤‖F‖:=
  (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)

theorem actualPalmMarkedEnvRealObsCovarianceOrdered (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (F G:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0)
    (s t:NNReal) (hst:s<t):
    (∫a,actualPalmMarkedEnvRealObs F a s*actualPalmMarkedEnvRealObs G a t ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      (inner ℂ (actualPalmSupClosureL2Map ρ hρ hρ1 F)
        ((actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P ((t:ℝ)-(s:ℝ)) (actualPalmSupClosureL2Map ρ hρ hρ1 G))).re:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let r:=fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedEnvRegularization a s,actualPalmMarkedEnvRegularization a t)
  let H:=fun z:ActualPalmConfig×ActualPalmConfig=>(F.1 z.1).re*(G.1 z.2).re
  have hr:Measurable r:=(actualPalmMarkedEnvRegularizationMeasurable _).prodMk (actualPalmMarkedEnvRegularizationMeasurable _)
  have hH:Measurable H:= (Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable F).comp measurable_fst)).mul
    (Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable G).comp measurable_snd))
  have hd:0≤(t:ℝ)-(s:ℝ):=sub_nonneg.mpr (by exact_mod_cast hst.le)
  let P:=actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp ((t:ℝ)-(s:ℝ)) hd
  change (∫a,H (r a) ∂μ)=_
  rw [←integral_map hr.aemeasurable hH.stronglyMeasurable.aestronglyMeasurable]
  unfold r
  rw [actualPalmMarkedEnvRegularizedPairLaw ρ hρ hρ1 p hp hpos s t hst]
  change (∫z:ActualPalmConfig×ActualPalmConfig,(F.1 z.1).re*(G.1 z.2).re ∂_)=_
  rw [actualPalmKernelRealPairIntegral]
  change (∫η,(F.1 η).re*((P G).1 η).re ∂actualPalmBernoulliMeasure ρ hρ hρ1)=_
  have he:∀η,(F.1 η).re*((P G).1 η).re=(star (F.1 η)*(P G).1 η).re:=by
    intro η
    rw [Complex.mul_re]
    change _=((starRingEnd ℂ) (F.1 η)).re*_ - ((starRingEnd ℂ) (F.1 η)).im*_
    rw [Complex.conj_re,Complex.conj_im,hF]
    ring
  simp_rw [he]
  rw [actualPalmSupBernoulliRealInner]
  change _=(inner ℂ (actualPalmSupClosureL2Map ρ hρ hρ1 F) (actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp ((t:ℝ)-(s:ℝ)) (actualPalmSupClosureL2Map ρ hρ hρ1 G))).re
  rw [actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp _ hd,actualPalmHilbertSemigroupIntertwine]

#print axioms actualPalmMarkedEnvRealObsMeasurable
#print axioms actualPalmMarkedEnvRealObsJointMeasurable
#print axioms actualPalmMarkedEnvRealObsBound
#print axioms actualPalmMarkedEnvRealObsCovarianceOrdered
end
end ASEPTwoPin
