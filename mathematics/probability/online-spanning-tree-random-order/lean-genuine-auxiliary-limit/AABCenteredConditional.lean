import AABActualMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1800000

variable {E : Type*} [Fintype E]

def physicalEdgeRate (e : E) (F : Replay E) (a : ℝ) (u : OfferSample E) : ℝ :=
  physicalRateFactor e a u * ∫ w,F e (a,priorOffers a u,w) ∂unitUniform

omit [Fintype E] in theorem physicalEdgeRate_measurable (e : E) (F : Replay E) (hF : ∀ e, Measurable (F e)) :
    Measurable (Function.uncurry (physicalEdgeRate e F)) := by
  have hm : Measurable (fun z : (ℝ × OfferSample E) × ℝ =>
        F e (z.1.1,priorOffers z.1.1 z.1.2,z.2)) :=
    (hF e).comp ((measurable_fst.comp measurable_fst).prodMk
      ((priorOffers_joint_measurable.comp measurable_fst).prodMk measurable_snd))
  exact (physicalRateFactor_measurable e).mul hm.stronglyMeasurable.integral_prod_right'.measurable

theorem replayRate_integrable_window (F : Replay E) (hF : ∀ e, Measurable (F e))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ e z, ‖F e z‖ ≤ K) (u : OfferSample E)
    {t s : ℝ} (hs : s < 1) :
    IntegrableOn (replayRate F u) (Ioc t s) := by
  have hm := (replayRate_measurable F hF).comp (measurable_const.prodMk measurable_id :
      Measurable (fun a : ℝ => (u,a)))
  let μ : Measure ℝ := volume.restrict (Ioc t s)
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (Ioc t s)) univ < ∞
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound hm.aestronglyMeasurable (replayRateBound E s K) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with a ha
  exact replayRate_norm_le F K hK hbound ha.2 hs u

theorem actual_edge_drift_swap (e : E) {t s : ℝ} (hs : s < 1)
    (C : Set (OfferSample E)) (hC : MeasurableSet C)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ e z, ‖F e z‖ ≤ K) :
    (∫ a in Ioc t s, ∫ u,C.indicator (physicalEdgeRate e F a) u ∂genuineMarkedArrival E) =
       ∫ u,C.indicator (fun v => ∫ a in Ioc t s,physicalEdgeRate e F a v) u ∂genuineMarkedArrival E := by
  let μ : Measure ℝ := volume.restrict (Ioc t s)
  let m := genuineMarkedArrival E
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (Ioc t s)) univ < ∞
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hCM : MeasurableSet {z : ℝ × OfferSample E | z.2 ∈ C} := hC.preimage measurable_snd
  have hm : Measurable (Function.uncurry (fun a => C.indicator (physicalEdgeRate e F a))) :=
    (physicalEdgeRate_measurable e F hF).indicator hCM
  have hi : Integrable (Function.uncurry (fun a => C.indicator (physicalEdgeRate e F a))) (μ.prod m) := by
    refine Integrable.of_bound hm.aestronglyMeasurable ((1-s)⁻¹*K) ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with a ha
    apply ae_of_all
    intro u
    by_cases hu : u ∈ C
    · change ‖C.indicator (physicalEdgeRate e F a) u‖ ≤ _
      rw [Set.indicator_of_mem hu,physicalEdgeRate,norm_mul]
      exact mul_le_mul (physicalRateFactor_norm_le e u ha.2 hs)
        (unitUniform_norm_integral_bound _ K (fun w => hbound e _)) (norm_nonneg _)
        (inv_nonneg.mpr (sub_nonneg.mpr hs.le))
    · change ‖C.indicator (physicalEdgeRate e F a) u‖ ≤ _
      rw [Set.indicator_of_notMem hu,norm_zero]
      exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hs.le)) hK
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  by_cases hu : u ∈ C <;> simp [hu,μ]

theorem replayRate_split_window (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s)
    (b : ℝ → ℝ) (hb : IntegrableOn b (Ioc 0 s)) :
    (∫ a,b a ∂windowVolume s) - (∫ a,b a ∂windowVolume t) = ∫ a in Ioc t s,b a := by
  have hd : Disjoint (Ioc (0:ℝ) t) (Ioc t s) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.1
  have hU : Ioc (0:ℝ) t ∪ Ioc t s = Ioc 0 s := by rw [Ioc_union_Ioc_eq_Ioc ht hts]
  have hA : IntegrableOn b (Ioc (0:ℝ) t) := hb.mono_set (Ioc_subset_Ioc_right hts)
  have hB : IntegrableOn b (Ioc t s) := hb.mono_set (Ioc_subset_Ioc_left ht)
  have he := setIntegral_union hd measurableSet_Ioc hA hB
  rw [hU] at he
  change (∫ a in Ioc 0 s,b a) - (∫ a in Ioc 0 t,b a) = _
  linarith only [he]

theorem actual_centered_past_increment (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) (hs : s < 1)
    (C : Set (OfferSample E)) (hC : MeasurableSet[markedPast E t] C)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ e z, ‖F e z‖ ≤ K) :
    (∫ u,C.indicator (fun v => replayTerminalError s F v - replayTerminalError t F v) u
        ∂genuineMarkedArrival E) = 0 := by
  let m := genuineMarkedArrival E
  let μ : Measure ℝ := volume.restrict (Ioc t s)
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (Ioc t s)) univ < ∞
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let x (e : E) (u : OfferSample E) := replayJump s F u e - replayJump t F u e
  let g (e : E) (u : OfferSample E) := ∫ a,physicalEdgeRate e F a u ∂μ
  let b (u : OfferSample E) := ∫ a,replayRate F u a ∂μ
  have hC' : MeasurableSet C := markedPast_le t C hC
  have hV : 0 ≤ (1-s)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hs.le)
  have hx (e) : Integrable (x e) m := by
    have hm := (replayJump_measurable s F hF e).sub (replayJump_measurable t F hF e)
    refine Integrable.of_bound hm.aestronglyMeasurable (K+K) (ae_of_all _ (fun u => ?_))
    exact (norm_sub_le _ _).trans (add_le_add (replayJump_norm_le s F K hK hbound u e)
      (replayJump_norm_le t F K hK hbound u e))
  have hgb (e) (u : OfferSample E) :
      ∀ᵐ a ∂μ, ‖physicalEdgeRate e F a u‖ ≤ (1-s)⁻¹*K := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with a ha
    unfold physicalEdgeRate
    rw [norm_mul]
    exact mul_le_mul (physicalRateFactor_norm_le e u ha.2 hs)
      (unitUniform_norm_integral_bound _ K (fun w => hbound e _)) (norm_nonneg _) hV
  have hg (e) : Integrable (g e) m := by
    have hm := ((physicalEdgeRate_measurable e F hF).comp measurable_swap).stronglyMeasurable
    refine Integrable.of_bound hm.integral_prod_right'.measurable.aestronglyMeasurable (((1-s)⁻¹*K)*μ.real univ)
      (ae_of_all _ (fun u => ?_))
    exact norm_integral_le_of_norm_le_const (hgb e u)
  have hEq (u) : (∑ e,g e u) = b u := by
    have hgi (e : E) : Integrable (fun a => physicalEdgeRate e F a u) μ := by
      have hm := (physicalEdgeRate_measurable e F hF).comp (measurable_id.prodMk measurable_const :
        Measurable (fun a => (a,u)))
      exact Integrable.of_bound hm.aestronglyMeasurable _ (hgb e u)
    change (∑ e, ∫ a,physicalEdgeRate e F a u ∂μ) = ∫ a,replayRate F u a ∂μ
    rw [← integral_finset_sum _ (fun e _ => hgi e)]
    apply integral_congr_ae
    filter_upwards [replayRate_weak_ae μ F u] with a ha
    exact (physicalRateFactor_replayRateStrict F u a).trans ha.symm
  have hb : Integrable b m :=
    (integrable_finset_sum _ (fun e _ => hg e)).congr (ae_of_all _ hEq)
  have hsplit (u) : replayTerminalError s F u - replayTerminalError t F u = (∑ e,x e u) - b u := by
    have hi := replayRate_integrable_window F hF K hK hbound u (t:=0) hs
    have hd := replayRate_split_window t s ht hts (replayRate F u) hi
    unfold replayTerminalError
    unfold x b
    rw [Finset.sum_sub_distrib]
    linarith only [hd]
  have hsum : (fun u => C.indicator (fun v => ∑ e,x e v) u) =
      fun u => ∑ e,C.indicator (x e) u := by
    funext u
    by_cases hu : u∈C <;> simp [hu]
  have hsum' : (fun u => C.indicator b u) = fun u => ∑ e,C.indicator (g e) u := by
    funext u
    by_cases hu : u∈C <;> simp [hu,hEq]
  have he (e) : (∫ u,C.indicator (x e) u ∂m) = ∫ u,C.indicator (g e) u ∂m :=
    (actual_conditional_edge_drift e ht hts hs C hC F hF K hK hbound).trans
      (actual_edge_drift_swap e hs C hC' F hF K hK hbound)
  have hbeta : (fun u => C.indicator (fun v => replayTerminalError s F v - replayTerminalError t F v) u) =
      fun u => C.indicator (fun v => ∑ e,x e v) u - C.indicator b u := by
    funext u
    by_cases hu : u ∈ C <;> simp [hu,hsplit]
  change (∫ u,C.indicator (fun v => replayTerminalError s F v - replayTerminalError t F v) u ∂m) = 0
  rw [hbeta]
  have hsint : Integrable (C.indicator (fun u => ∑ e,x e u)) m :=
    (integrable_finset_sum _ (fun e _ => hx e)).indicator hC'
  rw [integral_sub hsint (hb.indicator hC'),hsum,hsum',
    integral_finset_sum _ (fun e _ => (hx e).indicator hC'),
    integral_finset_sum _ (fun e _ => (hg e).indicator hC')]
  simp_rw [he]
  simp

#print axioms actual_centered_past_increment
#print axioms actual_edge_drift_swap
#print axioms replayRate_split_window
end AABFluid
