import ASEPActualPalmMarkedAdaptedRate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedIntegratedRateAdd (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):
    actualPalmMarkedIntegratedRate p i 0 s a+actualPalmMarkedIntegratedRate p i s d a=
      actualPalmMarkedIntegratedRate p i 0 (s+d) a:=by
  let f:=fun v:ℝ=>actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a v.toNNReal)
  have hf:Measurable f:=by simpa only [zero_add] using actualPalmMarkedRateTimeMeasurable p i 0 a
  have hI:∀u v:ℝ,u≤v→IntervalIntegrable f volume u v:=by
    intro u v huv
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable (p i)
      (Eventually.of_forall fun r=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (actualPalmMarkedRateBounds p hp i _).1]
        exact (actualPalmMarkedRateBounds p hp i _).2)
  have hE:actualPalmMarkedIntegratedRate p i s d a=∫v in (s:ℝ)..((s:ℝ)+(d:ℝ)),f v:=by
    unfold actualPalmMarkedIntegratedRate
    calc
      _=∫v in 0..(d:ℝ),f ((s:ℝ)+v):=by
        apply intervalIntegral.integral_congr
        intro v hv
        have hd:0≤(d:ℝ):=d.2
        rw [uIcc_of_le hd] at hv
        change actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (s+v.toNNReal))=actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a ((s:ℝ)+v).toNNReal)
        have hh:((s:ℝ)+v).toNNReal=s+v.toNNReal:=by
          rw [Real.toNNReal_add (r:=(s:ℝ)) (p:=v) s.2 hv.1,Real.toNNReal_coe]
        exact congrArg (fun r=>actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a r)) hh.symm
      _=_:=by simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a:=0) (b:=(d:ℝ)) f (s:ℝ)
  change actualPalmMarkedIntegratedRate p i 0 s a+actualPalmMarkedIntegratedRate p i s d a=actualPalmMarkedIntegratedRate p i 0 (s+d) a
  rw [hE]
  unfold actualPalmMarkedIntegratedRate
  simp only [zero_add,NNReal.coe_add]
  change (∫v in 0..(s:ℝ),f v)+(∫v in (s:ℝ)..((s:ℝ)+(d:ℝ)),f v)=∫v in 0..((s:ℝ)+(d:ℝ)),f v
  exact intervalIntegral.integral_add_adjacent_intervals (hI 0 s s.2) (hI (s:ℝ) ((s:ℝ)+(d:ℝ)) (le_add_of_nonneg_right d.2))

def actualPalmMarkedCompensatedCount (p:Fin 4→ℝ) (i:Fin 4) (t:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  (actualPalmMarkedCountRegularization a t i:ℝ)-actualPalmMarkedAdaptedCumulativeRate p i t a

theorem actualPalmMarkedCompensatedCountAdapted (p:Fin 4→ℝ) (i:Fin 4) (t:NNReal):
    @StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedCompensatedCount p i t):=by
  letI : MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
  have hf:Measurable (fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedCountRegularization a t i:ℝ)):=by
    have hcast:Measurable (fun n:ℕ=>(n:ℝ)):=measurable_of_countable _
    exact hcast.comp ((measurable_pi_apply i).comp (measurable_snd.comp (actualPalmMarkedNaturalPastEvaluation t t le_rfl)))
  exact hf.stronglyMeasurable.sub (actualPalmMarkedAdaptedCumulativeRateMeasurable p i t)

theorem actualPalmMarkedCompensatedCountIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (t:NNReal):
    Integrable (actualPalmMarkedCompensatedCount p i t) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  haveI:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  exact (actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i t).sub
      ((actualPalmMarkedIntegratedRateIntegrable _ p hp i 0 t).congr (actualPalmMarkedAdaptedCumulativeRateExactAE ρ hρ hρ1 p hp hpos i t).symm)

theorem actualPalmMarkedCompensatedCountIncrementAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (s d:NNReal):
    (fun a=>actualPalmMarkedCompensatedCount p i (s+d) a-actualPalmMarkedCompensatedCount p i s a)=ᶠ[ae (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)]
      actualPalmMarkedCompensatedIncrement p i s d:=by
  filter_upwards [actualPalmMarkedAdaptedCumulativeRateExactAE ρ hρ hρ1 p hp hpos i (s+d),
    actualPalmMarkedAdaptedCumulativeRateExactAE ρ hρ hρ1 p hp hpos i s] with a h1 h2
  unfold actualPalmMarkedCompensatedCount actualPalmMarkedCompensatedIncrement
  rw [h1,h2,←actualPalmMarkedIntegratedRateAdd p hp i s d a]
  ring

theorem actualPalmMarkedCompensatedCountMartingale (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4):
    (∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedCompensatedCount p i t))∧
    (∀t,Integrable (actualPalmMarkedCompensatedCount p i t) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp))∧
    ∀s t:NNReal,s≤t→∀B:Set ActualPalmMarkedRealTimePath,
      @MeasurableSet _ (actualPalmMarkedNaturalPast s) B→
      (∫a in B,actualPalmMarkedCompensatedCount p i t a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      ∫a in B,actualPalmMarkedCompensatedCount p i s a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp:=by
  refine ⟨actualPalmMarkedCompensatedCountAdapted p i,actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i,?_⟩
  intro s t hst B hB
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let d:=t-s
  have ht:s+d=t:=by dsimp [d];exact add_tsub_cancel_of_le hst
  have H:=actualPalmMarkedNaturalPastCompensation ρ hρ hρ1 p hp hpos i s d B hB
  have He:=ae_restrict_of_ae (s:=B) (actualPalmMarkedCompensatedCountIncrementAE ρ hρ hρ1 p hp hpos i s d)
  have HI: (∫a in B,actualPalmMarkedCompensatedCount p i (s+d) a-actualPalmMarkedCompensatedCount p i s a ∂μ)=0:=
    (integral_congr_ae He).trans H
  have h1:Integrable (actualPalmMarkedCompensatedCount p i (s+d)) (μ.restrict B):=(actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i _).integrableOn
  have h2:Integrable (actualPalmMarkedCompensatedCount p i s) (μ.restrict B):=(actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i _).integrableOn
  have Hsub:=integral_sub h1 h2
  exact sub_eq_zero.mp (by simpa only [ht] using Hsub.symm.trans HI)

#print axioms actualPalmMarkedIntegratedRateAdd
#print axioms actualPalmMarkedCompensatedCountAdapted
#print axioms actualPalmMarkedCompensatedCountIntegrable
#print axioms actualPalmMarkedCompensatedCountIncrementAE
#print axioms actualPalmMarkedCompensatedCountMartingale
end
end ASEPTwoPin
