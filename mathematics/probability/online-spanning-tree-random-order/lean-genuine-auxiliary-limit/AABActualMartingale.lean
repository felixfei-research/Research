import AABCheapMarkVariance

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

theorem actual_conditional_edge_drift (e : E) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s < 1)
    (C : Set (OfferSample E)) (hC : MeasurableSet[markedPast E t] C)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ e z, ‖F e z‖ ≤ K) :
    (∫ u,C.indicator (fun v => replayJump s F v e - replayJump t F v e) u ∂genuineMarkedArrival E) =
      ∫ a in Ioc t s, ∫ u,C.indicator
        (fun v => physicalRateFactor e a v * (∫ w,F e (a,priorOffers a v,w) ∂unitUniform)) u
           ∂genuineMarkedArrival E := by
  let m := genuineMarkedArrival E
  let R : Set (OfferTest E) := Ioc t s ×ˢ (C ×ˢ univ)
  let f := R.indicator (replayPolicy s (F e))
  have hC' : MeasurableSet C := markedPast_le t C hC
  have hR : MeasurableSet[offerPredictable E s] R :=
    MeasurableSpace.measurableSet_generateFrom ⟨t,s,ht,le_rfl,C,univ,hC,MeasurableSet.univ,rfl⟩
  have hf : @Measurable _ _ (offerPredictable E s) _ f :=
    (replayPolicy_predictable s (F e) (hF e)).indicator hR
  have hm : Measurable f := hf.mono (offerPredictable_le s) le_rfl
  have hI : Integrable (fun z : OfferTest E => physicalRateFactor e z.1 z.2.1 * f z)
      ((windowVolume s).prod (m.prod unitUniform)) := by
    have hm' := ((physicalRateFactor_measurable e).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul hm
    refine Integrable.of_bound hm'.aestronglyMeasurable ((1-s)⁻¹*K) ?_
    filter_upwards [window_prod_ae (m.prod unitUniform) s] with z hz
    rw [norm_mul]
    have hB : ‖f z‖ ≤ K := by
      by_cases hzR : z ∈ R
      · change ‖R.indicator (replayPolicy s (F e)) z‖ ≤ K
        rw [Set.indicator_of_mem hzR]
        exact hbound _ _
      · simp [f,Set.indicator_of_notMem hzR,hK]
    exact mul_le_mul (physicalRateFactor_norm_le e _ hz.2 hs) hB (norm_nonneg _)
      (inv_nonneg.mpr (sub_nonneg.mpr hs.le))
  have he := actual_marked_predictable_compensation_integral e (ht.trans hts) hs f hf.stronglyMeasurable
  rw [graphArrival_integral e s f hm,hazardArrival_integral e hs f hI] at he
  calc
    _ = ∫ u, (if (u e).1 ∈ Ioc 0 s then f (markedGraph e u) else 0) ∂m := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      by_cases hu : u ∈ C
      · rw [Set.indicator_of_mem hu]
        by_cases hts' : (u e).1 ∈ Ioc t s
        · have hhW : (u e).1 ∈ Ioc 0 s := ⟨ht.trans_lt hts'.1,hts'.2⟩
          have hh0 : (u e).1 ∉ Ioc 0 t := fun hp => (not_le_of_gt hts'.1) hp.2
          have hr : markedGraph e u ∈ R := ⟨hts',hu,mem_univ _⟩
          simp only [replayJump,if_pos hhW,if_neg hh0,sub_zero,f,Set.indicator_of_mem hr]
          simp [replayPolicy,predictableTime,predictablePrior,predictablePrice,markedGraph,hhW]
        · have hr : markedGraph e u ∉ R := fun hz => hts' hz.1
          by_cases hhW : (u e).1 ∈ Ioc 0 s
          · have hh0 : (u e).1 ∈ Ioc 0 t := ⟨hhW.1,le_of_not_gt (fun hl => hts' ⟨hl,hhW.2⟩)⟩
            simp only [replayJump,if_pos hhW,if_pos hh0,sub_self,f,Set.indicator_of_notMem hr]
          · have hh0 : (u e).1 ∉ Ioc 0 t := fun hz => hhW ⟨hz.1,hz.2.trans hts⟩
            simp only [replayJump,if_neg hhW,if_neg hh0,sub_self]
      · rw [Set.indicator_of_notMem hu]
        have hr : markedGraph e u ∉ R := fun hz => hu hz.2.1
        simp only [f,Set.indicator_of_notMem hr,ite_self]
    _ = _ := he.trans (by
      have hW : (windowVolume s).restrict (Ioc t s) = volume.restrict (Ioc t s) := by
        rw [windowVolume,Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        exact inter_eq_left.mpr fun a ha => ⟨ht.trans_lt ha.1,ha.2⟩
      rw [← hW,← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with a ha
      by_cases hta : a ∈ Ioc t s
      · rw [Set.indicator_of_mem hta]
        apply integral_congr_ae
        apply ae_of_all
        intro u
        change physicalRateFactor e a u * (∫ w,f (a,u,w) ∂unitUniform) = _
        by_cases hu : u ∈ C
        · rw [Set.indicator_of_mem hu]
          have hw : a ∈ Ioc 0 s := ⟨ht.trans_lt hta.1,hta.2⟩
          have hf' : (fun w => f (a,u,w)) = fun w => F e (a,priorOffers a u,w) := by
            funext w
            have hR' : (a,u,w) ∈ R := ⟨hta,hu,mem_univ _⟩
            simp only [f,Set.indicator_of_mem hR']
            simp [replayPolicy,predictableTime,predictablePrior,predictablePrice,hw]
          rw [hf']
        · rw [Set.indicator_of_notMem hu]
          have hf' : (fun w => f (a,u,w)) = fun _ => 0 := by
            funext w
            have hn : (a,u,w) ∉ R := fun hz => hu hz.2.1
            exact Set.indicator_of_notMem hn _
          rw [hf',integral_zero,mul_zero]
      · rw [Set.indicator_of_notMem hta]
        apply integral_eq_zero_of_ae
        apply ae_of_all
        intro u
        change physicalRateFactor e a u * (∫ w,f (a,u,w) ∂unitUniform) = 0
        have hf' : (fun w => f (a,u,w)) = fun _ => 0 := by
          funext w
          have hn : (a,u,w) ∉ R := fun hz => hta hz.1
          exact Set.indicator_of_notMem hn _
        rw [hf',integral_zero,mul_zero])

#print axioms actual_conditional_edge_drift
end AABFluid
