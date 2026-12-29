import ASEPFiniteRangeMarkedAdaptedRate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedIntegratedRateAdd (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    asepFiniteRangeMarkedIntegratedRate D p i 0 s a+asepFiniteRangeMarkedIntegratedRate D p i s d a=
      asepFiniteRangeMarkedIntegratedRate D p i 0 (s+d) a:=by
  let f:=fun v:ℝ=>asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)
  have hf:Measurable f:=by simpa only [zero_add] using asepFiniteRangeMarkedRateTimeMeasurable D p i 0 a
  have hI:∀u v:ℝ,u≤v→IntervalIntegrable f volume u v:=by
    intro u v huv
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable (p i)
      (Eventually.of_forall fun r=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (asepFiniteRangeMarkedRateBounds D p hp i _).1]
        exact (asepFiniteRangeMarkedRateBounds D p hp i _).2)
  have hE:asepFiniteRangeMarkedIntegratedRate D p i s d a=∫v in (s:ℝ)..((s:ℝ)+(d:ℝ)),f v:=by
    unfold asepFiniteRangeMarkedIntegratedRate
    calc
      _=∫v in 0..(d:ℝ),f ((s:ℝ)+v):=by
        apply intervalIntegral.integral_congr
        intro v hv
        have hd:0≤(d:ℝ):=d.2
        rw [uIcc_of_le hd] at hv
        change asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))=asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a ((s:ℝ)+v).toNNReal)
        have hh:((s:ℝ)+v).toNNReal=s+v.toNNReal:=by
          rw [Real.toNNReal_add (r:=(s:ℝ)) (p:=v) s.2 hv.1,Real.toNNReal_coe]
        exact congrArg (fun r=>asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a r)) hh.symm
      _=_:=by simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a:=0) (b:=(d:ℝ)) f (s:ℝ)
  change asepFiniteRangeMarkedIntegratedRate D p i 0 s a+asepFiniteRangeMarkedIntegratedRate D p i s d a=asepFiniteRangeMarkedIntegratedRate D p i 0 (s+d) a
  rw [hE]
  unfold asepFiniteRangeMarkedIntegratedRate
  simp only [zero_add,NNReal.coe_add]
  change (∫v in 0..(s:ℝ),f v)+(∫v in (s:ℝ)..((s:ℝ)+(d:ℝ)),f v)=∫v in 0..((s:ℝ)+(d:ℝ)),f v
  exact intervalIntegral.integral_add_adjacent_intervals (hI 0 s s.2) (hI (s:ℝ) ((s:ℝ)+(d:ℝ)) (le_add_of_nonneg_right d.2))

def asepFiniteRangeMarkedCompensatedCount (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  (asepFiniteRangeMarkedCountRegularization D a t i:ℝ)-asepFiniteRangeMarkedAdaptedCumulativeRate D p i t a

theorem asepFiniteRangeMarkedCompensatedCountAdapted (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (asepFiniteRangeMarkedCompensatedCount D p i t):=by
  letI : MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=asepFiniteRangeMarkedNaturalPast D t
  have hf:Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a t i:ℝ)):=by
    have hcast:Measurable (fun n:ℕ=>(n:ℝ)):=measurable_of_countable _
    exact hcast.comp ((measurable_pi_apply i).comp (measurable_snd.comp (asepFiniteRangeMarkedNaturalPastEvaluation D t t le_rfl)))
  exact hf.stronglyMeasurable.sub (asepFiniteRangeMarkedAdaptedCumulativeRateMeasurable D p i t)

theorem asepFiniteRangeMarkedCompensatedCountIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (t:NNReal):
    Integrable (asepFiniteRangeMarkedCompensatedCount D p i t) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  haveI:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  exact (asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i t).sub
      ((asepFiniteRangeMarkedIntegratedRateIntegrable D _ p hp i 0 t).congr (asepFiniteRangeMarkedAdaptedCumulativeRateExactAE D ρ hρ hρ1 p hp i t).symm)

theorem asepFiniteRangeMarkedCompensatedCountIncrementAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (s d:NNReal):
    (fun a=>asepFiniteRangeMarkedCompensatedCount D p i (s+d) a-asepFiniteRangeMarkedCompensatedCount D p i s a)=ᶠ[ae (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)]
      asepFiniteRangeMarkedCompensatedIncrement D p i s d:=by
  filter_upwards [asepFiniteRangeMarkedAdaptedCumulativeRateExactAE D ρ hρ hρ1 p hp i (s+d),
    asepFiniteRangeMarkedAdaptedCumulativeRateExactAE D ρ hρ hρ1 p hp i s] with a h1 h2
  unfold asepFiniteRangeMarkedCompensatedCount asepFiniteRangeMarkedCompensatedIncrement
  rw [h1,h2,←asepFiniteRangeMarkedIntegratedRateAdd D p hp i s d a]
  ring

theorem asepFiniteRangeMarkedCompensatedCountMartingale (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}):
    (∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (asepFiniteRangeMarkedCompensatedCount D p i t))∧
    (∀t,Integrable (asepFiniteRangeMarkedCompensatedCount D p i t) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp))∧
    ∀s t:NNReal,s≤t→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),
      @MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→
      (∫a in B,asepFiniteRangeMarkedCompensatedCount D p i t a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      ∫a in B,asepFiniteRangeMarkedCompensatedCount D p i s a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp:=by
  refine ⟨asepFiniteRangeMarkedCompensatedCountAdapted D p i,asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i,?_⟩
  intro s t hst B hB
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let d:=t-s
  have ht:s+d=t:=by dsimp [d];exact add_tsub_cancel_of_le hst
  have H:=asepFiniteRangeMarkedNaturalPastCompensation D ρ hρ hρ1 p hp i s d B hB
  have He:=ae_restrict_of_ae (s:=B) (asepFiniteRangeMarkedCompensatedCountIncrementAE D ρ hρ hρ1 p hp i s d)
  have HI: (∫a in B,asepFiniteRangeMarkedCompensatedCount D p i (s+d) a-asepFiniteRangeMarkedCompensatedCount D p i s a ∂μ)=0:=
    (integral_congr_ae He).trans H
  have h1:Integrable (asepFiniteRangeMarkedCompensatedCount D p i (s+d)) (μ.restrict B):=(asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i _).integrableOn
  have h2:Integrable (asepFiniteRangeMarkedCompensatedCount D p i s) (μ.restrict B):=(asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i _).integrableOn
  have Hsub:=integral_sub h1 h2
  exact sub_eq_zero.mp (by simpa only [ht] using Hsub.symm.trans HI)

#print axioms asepFiniteRangeMarkedIntegratedRateAdd
#print axioms asepFiniteRangeMarkedCompensatedCountAdapted
#print axioms asepFiniteRangeMarkedCompensatedCountIntegrable
#print axioms asepFiniteRangeMarkedCompensatedCountIncrementAE
#print axioms asepFiniteRangeMarkedCompensatedCountMartingale
end
end ASEPTwoPin
