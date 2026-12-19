import AABAnyFiniteGrid
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

omit [Fintype E] in theorem replayJump_right_eventually (F : Replay E) (u : OfferSample E)
    (e : E) (t : ℝ) : ∀ᶠ s in 𝓝[≥] t, replayJump s F u e = replayJump t F u e := by
  by_cases he : (u e).1 ≤ t
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hq : (u e).1 ≤ s := he.trans hs
    simp [replayJump,Set.mem_Ioc,he,hq]
  · have he' := lt_of_not_ge he
    filter_upwards [Ico_mem_nhdsGE he'] with s hs
    have hq : ¬(u e).1 ≤ s := not_le_of_gt hs.2
    simp [replayJump,Set.mem_Ioc,he,hq]

theorem replaySum_right_eventually (F : Replay E) (u : OfferSample E) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, (∑ e,replayJump s F u e) = ∑ e,replayJump t F u e := by
  have he : ∀ᶠ s in 𝓝[≥] t, ∀ e : E, replayJump s F u e = replayJump t F u e :=
    Filter.eventually_all.mpr (fun e => replayJump_right_eventually F u e t)
  filter_upwards [he] with s hs
  exact Finset.sum_congr rfl (fun e _ => hs e)

theorem replayTerminalError_rightContinuous (F : Replay E) (hF : ∀ e, Measurable (F e))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ e z, ‖F e z‖ ≤ K)
    (u : OfferSample E) {t h : ℝ} (ht : 0 ≤ t) (hth : t ≤ h) (hh : h < 1) :
    ContinuousWithinAt (fun a => replayTerminalError a F u) (Icc t h) t := by
  let b := replayRate F u
  have h0 : 0 ≤ h := ht.trans hth
  have hb : IntervalIntegrable b volume 0 h := (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr
    (replayRate_integrable_window F hF K hK hbound u hh)
  have hp := intervalIntegral.continuousOn_primitive_interval' (a:=0) hb left_mem_uIcc
  rw [uIcc_of_le h0] at hp
  have hp' := (hp t ⟨ht,hth⟩).mono (Icc_subset_Icc_left ht)
  have hsub : Icc t h ⊆ Ici t := fun _ hz => hz.1
  have hsum := (replaySum_right_eventually F u t).filter_mono (nhdsWithin_mono _ hsub)
  have he : (fun a => replayTerminalError a F u) =ᶠ[𝓝[Icc t h] t]
     (fun a => (∑ e,replayJump t F u e) - ∫ x in (0:ℝ)..a,b x) := by
    filter_upwards [hsum,self_mem_nhdsWithin] with a ha ha'
    unfold replayTerminalError
    rw [ha,intervalIntegral.integral_of_le (ht.trans ha'.1)]
    rfl
  unfold ContinuousWithinAt at hp' ⊢
  rw [tendsto_congr' he]
  have hs : replayTerminalError t F u = (∑ e,replayJump t F u e) - ∫ x in (0:ℝ)..t,b x := by
    unfold replayTerminalError
    rw [intervalIntegral.integral_of_le ht]
    rfl
  change Tendsto _ _ (𝓝 (replayTerminalError t F u))
  rw [hs]
  exact tendsto_const_nhds.sub hp'

theorem right_rational_witness (F : Replay E) (hF : ∀ e, Measurable (F e))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ e z, ‖F e z‖ ≤ K)
    (u : OfferSample E) {t h ε : ℝ} (ht : 0 ≤ t) (hth : t < h) (hh : h < 1)
    (he : ε < ‖replayTerminalError t F u‖) :
    ∃ q : ℚ, t < (q:ℝ) ∧ (q:ℝ) < h ∧ ε < ‖replayTerminalError q F u‖ := by
  have hc := (replayTerminalError_rightContinuous F hF K hK hbound u ht hth.le hh).norm
  have hev : {a | ε < ‖replayTerminalError a F u‖} ∈ 𝓝[Icc t h] t :=
    hc (Ioi_mem_nhds he)
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hm : t < min (t+d) h := lt_min (by linarith) hth
  obtain ⟨q,hqt,hq⟩ := exists_rat_btwn hm
  have hqd := hq.trans_le (min_le_left _ _)
  have hqh := hq.trans_le (min_le_right _ _)
  refine ⟨q,hqt,hqh, hD ⟨?_,hqt.le,hqh.le⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hqt)]
  linarith

#print axioms replayTerminalError_rightContinuous
#print axioms right_rational_witness
end AABFluid
