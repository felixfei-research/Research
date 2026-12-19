import AABGenuineJumpPaths

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

def Replay (E : Type*) := E → ℝ × (OfferSample E × ℝ) → ℝ

omit [Fintype E] in theorem strictPrior_replay (a t : ℝ) (hat : a < t) (ht : t ≤ 1) (u : OfferSample E) :
    priorOffers a (priorOffers t u) = priorOffers a u := by
  funext e
  by_cases he : (u e).1 < t
  · simp [priorOffers,he]
  · have he' : ¬(u e).1 < a := fun h => he (h.trans hat)
    have h2 : ¬(2:ℝ) < a := by linarith
    simp [priorOffers,he,he',h2]

omit [Fintype E] in theorem weakSurvival_replay (a t : ℝ) (hat : a < t) (ht : t ≤ 1) (u : OfferSample E) (e : E) :
    a ≤ (priorOffers t u e).1 ↔ a ≤ (u e).1 := by
  by_cases he : (u e).1 < t
  · simp [priorOffers,he]
  · have he' : a ≤ (u e).1 := hat.le.trans (le_of_not_gt he)
    have h2 : a ≤ (2:ℝ) := by linarith
    simp [priorOffers,he,h2,he']

def replayJump (h : ℝ) (F : Replay E) (u : OfferSample E) (e : E) : ℝ :=
  if (u e).1 ∈ Ioc 0 h then F e ((u e).1,priorOffers (u e).1 u,(u e).2) else 0

def replayRate (F : Replay E) (u : OfferSample E) (a : ℝ) : ℝ :=
  (1-a)⁻¹ * ∑ e : E, if a ≤ (u e).1 then
    ∫ w,F e (a,priorOffers a u,w) ∂unitUniform else 0

def replayRateStrict (F : Replay E) (u : OfferSample E) (a : ℝ) : ℝ :=
  (1-a)⁻¹ * ∑ e : E, if a < (u e).1 then
    ∫ w,F e (a,priorOffers a u,w) ∂unitUniform else 0

theorem replayRate_weak_ae (μ : Measure ℝ) [NoAtoms μ] (F : Replay E) (u : OfferSample E) :
    replayRate F u =ᵐ[μ] replayRateStrict F u := by
  have h (e : E) : ∀ᵐ a ∂μ, a ≠ (u e).1 := by simp [ae_iff]
  have he : ∀ᵐ a ∂μ, ∀ e : E, a ≠ (u e).1 := Filter.eventually_all.mpr h
  filter_upwards [he] with a ha
  unfold replayRate replayRateStrict
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [show a ≤ (u e).1 ↔ a < (u e).1 from le_iff_lt_or_eq.trans (or_iff_left (ha e))]

theorem replayRate_before_reconstruct (F : Replay E) (u : OfferSample E) (a t : ℝ)
    (hat : a < t) (ht : t ≤ 1) :
    replayRate F (priorOffers t u) a = replayRate F u a := by
  unfold replayRate
  simp only [weakSurvival_replay a t hat ht,strictPrior_replay a t hat ht]

theorem strictPrimitive_before_reconstruct (μ : Measure ℝ) (F : Replay E) (u : OfferSample E)
    (t : ℝ) (ht : t ≤ 1) :
    strictPrimitive μ (replayRate F (priorOffers t u)) t = strictPrimitive μ (replayRate F u) t := by
  unfold strictPrimitive
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iio] with a ha
  exact replayRate_before_reconstruct F u a t ha ht

theorem priorReplayJumpSum_reconstruct (h : ℝ) (F : Replay E) (u : OfferSample E) (t : ℝ)
    (ht : t ≤ 1) :
    beforeJumpSum (fun e => (priorOffers t u e).1) (replayJump h F (priorOffers t u)) t =
      beforeJumpSum (fun e => (u e).1) (replayJump h F u) t := by
  unfold beforeJumpSum
  apply Finset.sum_congr rfl
  intro e _
  dsimp only
  by_cases he : (u e).1 < t
  · have hh : priorOffers t u e = u e := by simp [priorOffers,he]
    rw [hh,if_pos he,if_pos he]
    unfold replayJump
    simp only [hh,strictPrior_replay (u e).1 t he ht]
  · have hh : priorOffers t u e = (2,0) := by simp [priorOffers,he]
    rw [hh,if_neg (show ¬(2:ℝ) < t by linarith),if_neg he]

def replayLeftError (μ : Measure ℝ) (h : ℝ) (F : Replay E) (u : OfferSample E) (t : ℝ) : ℝ :=
  beforeJumpSum (fun e => (u e).1) (replayJump h F u) t -
     strictPrimitive μ (replayRate F u) t

theorem replayLeftError_reconstruct (μ : Measure ℝ) (h : ℝ) (F : Replay E)
    (u : OfferSample E) (t : ℝ) (ht : t ≤ 1) :
    replayLeftError μ h F (priorOffers t u) t = replayLeftError μ h F u t := by
  unfold replayLeftError
  rw [priorReplayJumpSum_reconstruct h F u t ht,strictPrimitive_before_reconstruct μ F u t ht]

omit [Fintype E] in theorem priorOffers_joint_measurable :
    Measurable (fun z : ℝ × OfferSample E => priorOffers z.1 z.2) := by
  apply measurable_pi_lambda
  intro e
  exact ((measurable_pi_apply e).comp measurable_snd).piecewise
    (measurableSet_lt (measurable_fst.comp ((measurable_pi_apply e).comp measurable_snd)) measurable_fst)
    measurable_const

theorem replayJump_measurable (h : ℝ) (F : Replay E) (hF : ∀ e, Measurable (F e)) (e : E) :
    Measurable (fun u : OfferSample E => replayJump h F u e) := by
  have he := (measurable_pi_apply e : Measurable (fun u : OfferSample E => u e))
  have hT := measurable_fst.comp he
  have hW := measurable_snd.comp he
  have hp := priorOffers_joint_measurable.comp (hT.prodMk measurable_id)
  exact ((hF e).comp (hT.prodMk (hp.prodMk hW))).piecewise
    (measurableSet_Ioc.preimage hT) measurable_const

theorem replayRate_measurable (F : Replay E) (hF : ∀ e, Measurable (F e)) :
    Measurable (fun z : OfferSample E × ℝ => replayRate F z.1 z.2) := by
  have hp := (priorOffers_joint_measurable (E:=E)).comp
    (measurable_swap : Measurable (@Prod.swap (OfferSample E) ℝ))
  unfold replayRate
  refine ((measurable_const.sub measurable_snd).inv).mul (Finset.measurable_sum _ (fun e _ => ?_))
  have htest : Measurable (fun z : (OfferSample E × ℝ) × ℝ => F e (z.1.2,priorOffers z.1.2 z.1.1,z.2)) :=
    (hF e).comp ((measurable_snd.comp measurable_fst).prodMk
      ((hp.comp measurable_fst).prodMk measurable_snd))
  exact htest.stronglyMeasurable.integral_prod_right'.measurable.piecewise
    (measurableSet_le measurable_snd (measurable_fst.comp ((measurable_pi_apply e).comp measurable_fst)))
    measurable_const

theorem replayLeftError_measurable (μ : Measure ℝ) [SFinite μ] (h : ℝ)
    (F : Replay E) (hF : ∀ e, Measurable (F e)) :
    Measurable (fun z : ℝ × OfferSample E => replayLeftError μ h F z.2 z.1) := by
  unfold replayLeftError beforeJumpSum strictPrimitive
  refine (Finset.measurable_sum _ (fun e _ => ?_)).sub ?_
  · exact ((replayJump_measurable h F hF e).comp measurable_snd).piecewise
      (measurableSet_lt (measurable_fst.comp ((measurable_pi_apply e).comp measurable_snd))
        measurable_fst) measurable_const
  · have hb := replayRate_measurable F hF
    let g (z : (ℝ × OfferSample E) × ℝ) := if z.2 < z.1.1 then replayRate F z.1.2 z.2 else 0
    have hg : Measurable g := (hb.comp ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd)).piecewise (measurableSet_lt measurable_snd
        (measurable_fst.comp measurable_fst)) measurable_const
    have he (z : ℝ × OfferSample E) :
        (∫ x in Iio z.1,replayRate F z.2 x ∂μ) = ∫ x,g (z,x) ∂μ := by
      rw [← integral_indicator measurableSet_Iio]
      rfl
    simp_rw [he]
    exact hg.stronglyMeasurable.integral_prod_right'.measurable

theorem replayLeftError_predictable (μ : Measure ℝ) [SFinite μ] (h : ℝ)
    (F : Replay E) (hF : ∀ e, Measurable (F e)) :
    @Measurable _ _ (offerPredictable E h) _ (fun z : OfferTest E =>
      replayLeftError μ h F (predictablePrior h z) (predictableTime h z)) := by
  have hm := replayLeftError_measurable μ h F hF
  have ht := predictableTime_measurable (E:=E) h
  have hu := observable_prior_predictable (E:=E) h
  letI : MeasurableSpace (OfferTest E) := offerPredictable E h
  exact hm.comp (ht.prodMk hu)

theorem replayLeftError_actual_on_window (μ : Measure ℝ) (h : ℝ) (hh : h ≤ 1)
    (F : Replay E) (z : OfferTest E) (hz : z.1 ∈ Ioc 0 h) :
    replayLeftError μ h F (predictablePrior h z) (predictableTime h z) =
      replayLeftError μ h F z.2.1 z.1 := by
  simp only [predictablePrior,predictableTime,if_pos hz]
  exact replayLeftError_reconstruct μ h F z.2.1 z.1 (hz.2.trans hh)

#print axioms replayLeftError_predictable
#print axioms replayRate_weak_ae
#print axioms replayLeftError_reconstruct
end AABFluid
