import AABActualVariance

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1800000

variable {E : Type*} [Fintype E]

theorem unitUniform_norm_integral_bound (f : ℝ → ℝ) (C : ℝ) (hC : ∀ w, ‖f w‖ ≤ C) :
    ‖∫ w,f w ∂unitUniform‖ ≤ C := by
  simpa using (norm_integral_le_of_norm_le_const (μ:=unitUniform) (ae_of_all _ hC))

def replayRateBound (E : Type*) [Fintype E] (h C : ℝ) : ℝ := (1-h)⁻¹ * (Fintype.card E * C)

omit [Fintype E] in theorem physicalRateFactor_norm_le (e : E) (u : OfferSample E) {h a : ℝ}
    (ha : a ≤ h) (hh : h < 1) :
    ‖physicalRateFactor e a u‖ ≤ (1-h)⁻¹ := by
  have h1 : 0 < 1-h := sub_pos.mpr hh
  have h2 : 1-h ≤ 1-a := sub_le_sub_left ha 1
  have h3 := inv_anti₀ h1 h2
  have hn : 0 ≤ (1-a)⁻¹ := inv_nonneg.mpr (h1.le.trans h2)
  unfold physicalRateFactor
  split
  · rwa [Real.norm_eq_abs,abs_of_nonneg hn]
  · simpa [norm_zero] using (inv_nonneg.mpr h1.le)

theorem replayRate_norm_le (F : Replay E) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ e z, ‖F e z‖ ≤ C) {h a : ℝ} (ha : a ≤ h) (hh : h < 1)
    (u : OfferSample E) :
    ‖replayRate F u a‖ ≤ replayRateBound E h C := by
  have h1 : 0 < 1-h := sub_pos.mpr hh
  have h2 : 1-h ≤ 1-a := sub_le_sub_left ha 1
  have h3 := inv_anti₀ h1 h2
  have hn : 0 ≤ (1-a)⁻¹ := inv_nonneg.mpr (h1.le.trans h2)
  have hs : ‖∑ e : E, if a ≤ (u e).1 then
      ∫ w,F e (a,priorOffers a u,w) ∂unitUniform else 0‖ ≤ Fintype.card E * C := by
    refine (norm_sum_le _ _).trans ?_
    have he (e : E) : ‖if a ≤ (u e).1 then
      ∫ w,F e (a,priorOffers a u,w) ∂unitUniform else 0‖ ≤ C := by
      split
      · exact unitUniform_norm_integral_bound _ C (fun w => hF e _)
      · rwa [norm_zero]
    simpa using Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => he e)
  unfold replayRate replayRateBound
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hn]
  exact mul_le_mul h3 hs (norm_nonneg _) (inv_nonneg.mpr h1.le)

omit [Fintype E] in theorem replayJump_norm_le (h : ℝ) (F : Replay E) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ e z, ‖F e z‖ ≤ C) (u : OfferSample E) (e : E) :
    ‖replayJump h F u e‖ ≤ C := by
  unfold replayJump
  split
  · exact hF _ _
  · rwa [norm_zero]

theorem windowVolume_real_mass (h : ℝ) (h0 : 0 ≤ h) : (windowVolume h).real univ = h := by
  rw [Measure.real,windowVolume,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal h0]

def replayLeftBound (E : Type*) [Fintype E] (h C : ℝ) : ℝ :=
  Fintype.card E * C + replayRateBound E h C * h

theorem replayLeftError_norm_le (F : Replay E) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ e z, ‖F e z‖ ≤ C) {h : ℝ} (h0 : 0 ≤ h) (hh : h < 1)
    (u : OfferSample E) (t : ℝ) :
    ‖replayLeftError (windowVolume h) h F u t‖ ≤ replayLeftBound E h C := by
  let W := windowVolume h
  let B := replayRateBound E h C
  have hB : 0 ≤ B := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hh.le))
      (mul_nonneg (Nat.cast_nonneg _) hC)
  have hi : ‖∫ x in Iio t,replayRate F u x ∂W‖ ≤ B*h := by
    have he : ∀ᵐ x ∂W.restrict (Iio t), ‖replayRate F u x‖ ≤ B := by
      apply ae_restrict_of_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
      exact replayRate_norm_le F C hC hF hx.2 hh u
    refine (norm_integral_le_of_norm_le_const he).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB
    rw [← windowVolume_real_mass h h0]
    rw [Measure.real,Measure.restrict_apply_univ]
    exact ENNReal.toReal_mono (measure_ne_top W univ) (measure_mono (subset_univ _))
  have hj : ‖beforeJumpSum (fun e => (u e).1) (replayJump h F u) t‖ ≤ Fintype.card E * C := by
    unfold beforeJumpSum
    refine (norm_sum_le _ _).trans ?_
    have he (e : E) : ‖if (u e).1 < t then replayJump h F u e else 0‖ ≤ C := by
      split
      · exact replayJump_norm_le h F C hC hF u e
      · rwa [norm_zero]
    simpa using Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => he e)
  exact (norm_sub_le _ _).trans (add_le_add hj hi)

theorem window_prod_ae {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν] (h : ℝ) :
    ∀ᵐ z ∂(windowVolume h).prod ν, z.1 ∈ Ioc 0 h := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
  exact (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun _ ha => ae_of_all _ (fun _ => ha))

omit [Fintype E] in theorem physicalRateFactor_measurable (e : E) :
    Measurable (fun z : ℝ × OfferSample E => physicalRateFactor e z.1 z.2) := by
  exact ((measurable_const.sub measurable_fst).inv).piecewise
    (measurableSet_lt measurable_fst (measurable_fst.comp ((measurable_pi_apply e).comp measurable_snd)))
    measurable_const

theorem bounded_replay_ito_isometry (h : ℝ) (h0 : 0 ≤ h) (hh : h < 1)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ e z, ‖F e z‖ ≤ C) :
    (∫ u,(replayTerminalError h F u)^2 ∂genuineMarkedArrival E) =
      ∑ e, ∫ u,(replayJump h F u e)^2 ∂genuineMarkedArrival E := by
  let W := windowVolume h
  let m := genuineMarkedArrival E
  let L := replayLeftBound E h C
  let V := (1-h)⁻¹
  have hV : 0 ≤ V := inv_nonneg.mpr (sub_nonneg.mpr hh.le)
  have hL : 0 ≤ L := (norm_nonneg (replayLeftError W h F (fun _ => (0,0)) 0)).trans
    (replayLeftError_norm_le F C hC hbound h0 hh _ _)
  apply actual_replay_ito_isometry h h0 hh F hF
  · intro e
    have hm : Measurable (fun z : OfferTest E =>
       physicalRateFactor e z.1 z.2.1 * weightedReplay h F e z) :=
      ((physicalRateFactor_measurable e).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((weightedReplay_predictable h F hF e).mono (offerPredictable_le h) le_rfl)
    refine Integrable.of_bound hm.aestronglyMeasurable (V*(L*C)) ?_
    filter_upwards [window_prod_ae (m.prod unitUniform) h] with z hz
    unfold weightedReplay
    rw [replayLeftError_actual_on_window _ _ hh.le _ _ hz,norm_mul,norm_mul]
    refine mul_le_mul (physicalRateFactor_norm_le e _ hz.2 hh) ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hV
    exact mul_le_mul (replayLeftError_norm_le F C hC hbound h0 hh _ _) (hbound e _)
      (norm_nonneg _) hL
  · intro e
    have hp : Measurable (fun z : ℝ × OfferSample E => ∫ w,F e (z.1,priorOffers z.1 z.2,w) ∂unitUniform) := by
      have hm : Measurable (fun z : (ℝ × OfferSample E) × ℝ =>
          F e (z.1.1,priorOffers z.1.1 z.1.2,z.2)) :=
        (hF e).comp ((measurable_fst.comp measurable_fst).prodMk
          ((priorOffers_joint_measurable.comp measurable_fst).prodMk measurable_snd))
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hm : Measurable (Function.uncurry (edgeSecondCross h F e)) :=
      (replayLeftError_measurable W h F hF).mul ((physicalRateFactor_measurable e).mul hp)
    refine Integrable.of_bound hm.aestronglyMeasurable (L*(V*C)) ?_
    filter_upwards [window_prod_ae m h] with z hz
    change ‖replayLeftError W h F z.2 z.1 * (physicalRateFactor e z.1 z.2 *
      ∫ w,F e (z.1,priorOffers z.1 z.2,w) ∂unitUniform)‖ ≤ L*(V*C)
    rw [norm_mul,norm_mul]
    refine mul_le_mul (replayLeftError_norm_le F C hC hbound h0 hh _ _) ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hL
    exact mul_le_mul (physicalRateFactor_norm_le e _ hz.2 hh)
      (unitUniform_norm_integral_bound _ C (fun w => hbound e _)) (norm_nonneg _) hV
  · intro e
    have hm : Measurable (fun u => replayLeftError W h F u (u e).1 * replayJump h F u e) :=
      ((replayLeftError_measurable W h F hF).comp
        ((measurable_fst.comp (measurable_pi_apply e)).prodMk measurable_id)).mul
        (replayJump_measurable h F hF e)
    refine Integrable.of_bound hm.aestronglyMeasurable (L*C) (ae_of_all _ (fun u => ?_))
    rw [norm_mul]
    exact mul_le_mul (replayLeftError_norm_le F C hC hbound h0 hh _ _)
      (replayJump_norm_le h F C hC hbound u e) (norm_nonneg _) hL
  · intro e
    refine Integrable.of_bound ((replayJump_measurable h F hF e).pow_const 2).aestronglyMeasurable (C^2)
      (ae_of_all _ (fun u => ?_))
    rw [norm_pow]
    gcongr
    exact replayJump_norm_le h F C hC hbound u e
  · apply ae_of_all
    intro u
    have hm := (replayRate_measurable F hF).comp (measurable_const.prodMk measurable_id :
      Measurable (fun a : ℝ => (u,a)))
    refine Integrable.of_bound hm.aestronglyMeasurable (replayRateBound E h C) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with a ha
    exact replayRate_norm_le F C hC hbound ha.2 hh u

#print axioms bounded_replay_ito_isometry
#print axioms replayRate_norm_le
#print axioms replayLeftError_norm_le
end AABFluid
