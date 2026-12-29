import ASEPActualPalmMarkedHistoryLIntegral
import ASEPActualPalmMarkedPointwiseDynkin
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedHistorySupExpectation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)<t)
    (A:Set (Fin (n+1)→ActualPalmMarkedState)) (hA:MeasurableSet A)
    (F:actualPalmMarkedSupClosure) (hF:∀u,0≤(F.1 u).re):
    (∫a in (fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedPathState a (τ j)) ⁻¹' A,
      (F.1 (actualPalmMarkedPathState a t)).re ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    ∫h in A,((actualPalmMarkedSupTime p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) F).1 (h (Fin.last n))).re
      ∂actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=actualPalmMarkedFiniteGridProbability ρ hρ hρ1 p hp n τ hτ.monotone
  let B:=(fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedPathState a (τ j)) ⁻¹' A
  let T:=actualPalmMarkedSupTime p hp ((t:ℝ)-(τ (Fin.last n):ℝ))
  have hd:0≤(t:ℝ)-(τ (Fin.last n):ℝ):=sub_nonneg.mpr (by exact_mod_cast ht.le)
  have hTf:∀u,0≤((T F).1 u).re:=by
    intro u
    unfold T
    rw [actualPalmMarkedSupTimeNonneg p hp _ hd]
    exact actualPalmMarkedInfinitePositive p hp _ hd F hF u
  have hM:Measurable (fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedPathState a t)).re):=
    Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable F).comp (actualPalmMarkedPathStateMeasurable _))
  have hMT:Measurable (fun h:Fin (n+1)→ActualPalmMarkedState=>((T F).1 (h (Fin.last n))).re):=
    Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable (T F)).comp (measurable_pi_apply _))
  have hI:Integrable (fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedPathState a t)).re) (μ.restrict B):=Integrable.of_bound
    hM.stronglyMeasurable.aestronglyMeasurable ‖F‖ (Eventually.of_forall fun a=> (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _))
  have hIT:Integrable (fun h:Fin (n+1)→ActualPalmMarkedState=>((T F).1 (h (Fin.last n))).re) (ν.restrict A):=Integrable.of_bound
    hMT.stronglyMeasurable.aestronglyMeasurable ‖T F‖ (Eventually.of_forall fun h=> (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) (T F).1 _))
  change (∫a in B,(F.1 (actualPalmMarkedPathState a t)).re ∂μ)=∫h in A,((T F).1 (h (Fin.last n))).re ∂ν
  have ha:0≤∫a in B,(F.1 (actualPalmMarkedPathState a t)).re ∂μ:=integral_nonneg (fun a=>hF (actualPalmMarkedPathState a t))
  have hb:0≤∫h in A,((T F).1 (h (Fin.last n))).re ∂ν:=integral_nonneg (fun h=>hTf (h (Fin.last n)))
  suffices H:ENNReal.ofReal (∫a in B,(F.1 (actualPalmMarkedPathState a t)).re ∂μ)=ENNReal.ofReal (∫h in A,((T F).1 (h (Fin.last n))).re ∂ν) by
    simpa only [ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb] using congrArg ENNReal.toReal H
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>hF _),ofReal_integral_eq_lintegral_ofReal hIT (Eventually.of_forall fun _=>hTf _)]
  have H:=actualPalmMarkedHistoryLIntegral ρ hρ hρ1 p hp n τ hτ t ht A hA (fun u=>ENNReal.ofReal (F.1 u).re)
    (ENNReal.measurable_ofReal.comp (Complex.continuous_re.measurable.comp (actualPalmMarkedSupObservableMeasurable F)))
  rw [H]
  apply lintegral_congr
  intro h
  haveI:IsProbabilityMeasure (actualPalmMarkedTransitionMeasure p hp _ hd (h (Fin.last n))):=actualPalmMarkedTransitionProbability p hp _ hd _
  rw [actualPalmMarkedSupObservableNonnegativeLIntegral _ F hF,actualPalmMarkedTransitionSupIntegral]
  unfold T
  rw [actualPalmMarkedSupTimeNonneg p hp _ hd]

#print axioms actualPalmMarkedHistorySupExpectation
end
end ASEPTwoPin
