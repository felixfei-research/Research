import AABActualMomentIntegral

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

def weightedReplay (h : ℝ) (F : Replay E) (e : E) (z : OfferTest E) : ℝ :=
  replayLeftError (windowVolume h) h F (predictablePrior h z) (predictableTime h z) *
     replayPolicy h (F e) z

theorem weightedReplay_predictable (h : ℝ) (F : Replay E) (hF : ∀ e, Measurable (F e)) (e : E) :
    @Measurable _ _ (offerPredictable E h) _ (weightedReplay h F e) := by
  have hL := replayLeftError_predictable (windowVolume h) h F hF
  have hP := replayPolicy_predictable h (F e) (hF e)
  letI : MeasurableSpace (OfferTest E) := offerPredictable E h
  exact hL.mul hP

theorem genuine_weighted_cross_edge (e : E) {h : ℝ} (h0 : 0 ≤ h) (hh : h < 1)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (hi : Integrable (fun z : OfferTest E =>
        physicalRateFactor e z.1 z.2.1 * weightedReplay h F e z)
        ((windowVolume h).prod ((genuineMarkedArrival E).prod unitUniform))) :
    (∫ u,replayLeftError (windowVolume h) h F u (u e).1 * replayJump h F u e
       ∂genuineMarkedArrival E) =
      ∫ a, (∫ u, replayLeftError (windowVolume h) h F u a *
        (physicalRateFactor e a u * (∫ w,F e (a,priorOffers a u,w) ∂unitUniform))
          ∂genuineMarkedArrival E) ∂windowVolume h := by
  let f := weightedReplay h F e
  have hf := weightedReplay_predictable h F hF e
  have hfa : Measurable f := hf.mono (offerPredictable_le h) le_rfl
  have he := actual_marked_predictable_compensation_integral e h0 hh f hf.stronglyMeasurable
  rw [graphArrival_integral e h f hfa,hazardArrival_integral e hh f hi] at he
  calc
    _ = ∫ u, (if (u e).1 ∈ Ioc 0 h then f (markedGraph e u) else 0) ∂genuineMarkedArrival E := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      by_cases hu : (u e).1 ∈ Ioc 0 h
      · simp only [replayJump,if_pos hu]
        rw [show f (markedGraph e u) =
          replayLeftError (windowVolume h) h F u (u e).1 * F e ((u e).1,priorOffers (u e).1 u,(u e).2) by
          unfold f weightedReplay
          rw [replayLeftError_actual_on_window _ _ hh.le _ _ hu]
          simp [markedGraph,replayPolicy,predictableTime,predictablePrior,predictablePrice,hu]]
      · simp [replayJump,hu]
    _ = _ := he.trans (by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with a ha
      apply integral_congr_ae
      apply ae_of_all
      intro u
      have hf' : (fun w => f (a,u,w)) = fun w =>
          replayLeftError (windowVolume h) h F u a * F e (a,priorOffers a u,w) := by
        funext w
        unfold f weightedReplay
        rw [replayLeftError_actual_on_window _ _ hh.le _ _ ha]
        simp [replayPolicy,predictableTime,predictablePrior,predictablePrice,ha]
      change physicalRateFactor e a u * (∫ w,f (a,u,w) ∂unitUniform) = _
      rw [hf',integral_const_mul]
      ring)

theorem physicalRateFactor_replayRateStrict (F : Replay E) (u : OfferSample E) (a : ℝ) :
    (∑ e, physicalRateFactor e a u * (∫ w,F e (a,priorOffers a u,w) ∂unitUniform)) =
      replayRateStrict F u a := by
  unfold physicalRateFactor replayRateStrict
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp

#print axioms genuine_weighted_cross_edge
end AABFluid
