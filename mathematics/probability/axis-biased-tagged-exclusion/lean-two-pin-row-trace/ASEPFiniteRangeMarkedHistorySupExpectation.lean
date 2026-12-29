import ASEPFiniteRangeMarkedHistoryLIntegral
import ASEPFiniteRangeMarkedPointwiseDynkin
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedHistorySupExpectation (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)<t)
    (A:Set (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) (hA:MeasurableSet A)
    (F:asepFiniteRangeMarkedSupClosure D) (hF:∀u,0≤(F.1 u).re):
    (∫a in (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedPathState D a (τ j)) ⁻¹' A,
      (F.1 (asepFiniteRangeMarkedPathState D a t)).re ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    ∫h in A,((asepFiniteRangeMarkedSupTime D p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) F).1 (h (Fin.last n))).re
      ∂asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp n τ hτ.monotone
  let B:=(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedPathState D a (τ j)) ⁻¹' A
  let T:=asepFiniteRangeMarkedSupTime D p hp ((t:ℝ)-(τ (Fin.last n):ℝ))
  have hd:0≤(t:ℝ)-(τ (Fin.last n):ℝ):=sub_nonneg.mpr (by exact_mod_cast ht.le)
  have hTf:∀u,0≤((T F).1 u).re:=by
    intro u
    unfold T
    rw [asepFiniteRangeMarkedSupTimeNonneg D p hp _ hd]
    exact asepFiniteRangeMarkedInfinitePositive D p hp _ hd F hF u
  have hM:Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedPathState D a t)).re):=
    Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D F).comp (asepFiniteRangeMarkedPathStateMeasurable D _))
  have hMT:Measurable (fun h:Fin (n+1)→(ASEPFiniteRangeMarkedState D)=>((T F).1 (h (Fin.last n))).re):=
    Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D (T F)).comp (measurable_pi_apply _))
  have hI:Integrable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedPathState D a t)).re) (μ.restrict B):=Integrable.of_bound
    hM.stronglyMeasurable.aestronglyMeasurable ‖F‖ (Eventually.of_forall fun a=> (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _))
  have hIT:Integrable (fun h:Fin (n+1)→(ASEPFiniteRangeMarkedState D)=>((T F).1 (h (Fin.last n))).re) (ν.restrict A):=Integrable.of_bound
    hMT.stronglyMeasurable.aestronglyMeasurable ‖T F‖ (Eventually.of_forall fun h=> (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) (T F).1 _))
  change (∫a in B,(F.1 (asepFiniteRangeMarkedPathState D a t)).re ∂μ)=∫h in A,((T F).1 (h (Fin.last n))).re ∂ν
  have ha:0≤∫a in B,(F.1 (asepFiniteRangeMarkedPathState D a t)).re ∂μ:=integral_nonneg (fun a=>hF (asepFiniteRangeMarkedPathState D a t))
  have hb:0≤∫h in A,((T F).1 (h (Fin.last n))).re ∂ν:=integral_nonneg (fun h=>hTf (h (Fin.last n)))
  suffices H:ENNReal.ofReal (∫a in B,(F.1 (asepFiniteRangeMarkedPathState D a t)).re ∂μ)=ENNReal.ofReal (∫h in A,((T F).1 (h (Fin.last n))).re ∂ν) by
    simpa only [ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb] using congrArg ENNReal.toReal H
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>hF _),ofReal_integral_eq_lintegral_ofReal hIT (Eventually.of_forall fun _=>hTf _)]
  have H:=asepFiniteRangeMarkedHistoryLIntegral D ρ hρ hρ1 p hp n τ hτ t ht A hA (fun u=>ENNReal.ofReal (F.1 u).re)
    (ENNReal.measurable_ofReal.comp (Complex.continuous_re.measurable.comp (asepFiniteRangeMarkedSupObservableMeasurable D F)))
  rw [H]
  apply lintegral_congr
  intro h
  haveI:IsProbabilityMeasure (asepFiniteRangeMarkedTransitionMeasure D p hp _ hd (h (Fin.last n))):=asepFiniteRangeMarkedTransitionProbability D p hp _ hd _
  rw [asepFiniteRangeMarkedSupObservableNonnegativeLIntegral D _ F hF,asepFiniteRangeMarkedTransitionSupIntegral D]
  unfold T
  rw [asepFiniteRangeMarkedSupTimeNonneg D p hp _ hd]

#print axioms asepFiniteRangeMarkedHistorySupExpectation
end
end ASEPTwoPin
