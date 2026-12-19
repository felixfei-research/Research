import MZFeedbackUnrestrictedHistory
import MZFeedbackL2Primitive

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
local notation "primitive" => MZRaw.prim
namespace MZFeedbackUnrestricted
open MZResidue
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem feedbackLp_of_uniform_sq_bound (r : ℝ → E) (hr : LocallyIntegrable r volume)
    (hr₂ : LocallyIntegrable (fun s=>‖r s‖^2) volume)
    (C : ℝ) (hb : ∀ t≥0,(∫ s in (0:ℝ)..t, ‖r s‖^2)≤C) :
    ∃ p : L2, Causal p ∧ (∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), p t=r t) ∧ ‖p‖^2≤C := by
  have hI : IntegrableOn (fun s => ‖r s‖^2) (Ioi 0) volume := by
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (C) 0
      (b:=id) ?_ tendsto_id ?_
    · intro t
      exact ((hr₂.integrableOn_isCompact (isCompact_Icc (a:=(0:ℝ)) (b:=t))).mono_set Ioc_subset_Icc_self)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      change (∫ x in (0:ℝ)..t, |‖r x‖^2|) ≤ _
      simpa only [abs_of_nonneg (sq_nonneg ‖r _‖)] using hb t ht
  have hbound : (∫ s in Ioi (0:ℝ), ‖r s‖^2)≤C := by
    exact le_of_tendsto (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hI (b:=id) tendsto_id)
      (Filter.Eventually.mono (eventually_ge_atTop (0:ℝ)) hb)
  let R := (Ioi (0:ℝ)).indicator r
  have hM : MemLp R 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (hr.aestronglyMeasurable.indicator measurableSet_Ioi)).mpr
    have he : (fun t=>‖R t‖^2)=(Ioi (0:ℝ)).indicator (fun s => ‖r s‖^2) := by
      funext s
      by_cases hs : s∈Ioi (0:ℝ) <;> simp [R,hs]
    rw [he,integrable_indicator_iff measurableSet_Ioi]
    exact hI
  let p := hM.toLp R
  have hp : Causal p := by
    filter_upwards [hM.coeFn_toLp] with s hs hn
    rw [hs,show R s=0 from indicator_of_notMem (show s∉Ioi (0:ℝ) from not_lt.mpr hn.le) r]
  have hpr : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), p t=r t := by
    filter_upwards [Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hM.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioi] with s hs hn
    rw [hs,show R s=r s from indicator_of_mem hn r]
  have hP : ‖p‖^2 = ∫ s in Ioi (0:ℝ), ‖r s‖^2 := by
    rw [norm_sq_toLp R hM,← integral_indicator measurableSet_Ioi]
    congr 1
    funext s
    by_cases hs : s∈Ioi (0:ℝ) <;> simp [R,hs]
  exact ⟨p,hp,hpr,hP.le.trans hbound⟩

theorem feedback_lp_square_locally_integrable (p : L2) :
    LocallyIntegrable (fun s => ‖p s‖^2) volume :=
  ((memLp_two_iff_integrable_sq_norm (Lp.memLp p).aestronglyMeasurable).mp
    (Lp.memLp p)).locallyIntegrable

set_option maxHeartbeats 1400000 in
theorem original_feedback_zero_initial_H3
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ} (hρ : 0<ρ)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v)
    {f : L2} {q : ℝ → H} {r : ℝ → E}
    (h : OriginalFeedbackHistory U J ρ 0 f r q)
    (hr₂ : LocallyIntegrable (fun s => ‖r s‖^2) volume) :
    (∀ t≥0, ‖q t‖≤‖f‖/Real.sqrt (2*ρ)) ∧
      ∃ p : L2, Causal p ∧ (∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), p t=r t) ∧ ‖p‖≤‖f‖/ρ := by
  obtain ⟨hq,hq0,hr,hf,ho,hG⟩ := h
  let hf₂ := feedback_lp_square_locally_integrable f
  have hF (t : ℝ) (ht : 0≤t) : (∫ s in (0:ℝ)..t, ‖f s‖^2)≤‖f‖^2 := by
    have hM := Lp.memLp f
    have hN : ‖f‖^2 = ∫ s, ‖f s‖^2 := by simpa only [Lp.toLp_coeFn] using norm_sq_toLp (f : ℝ → E) hM
    rw [intervalIntegral.integral_of_le ht,hN]
    change (∫ s in Ioc (0:ℝ) t, ‖f s‖^2) ≤ ∫ s, ‖f s‖^2
    exact integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall fun s=>sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mp hM)
  have hup (t : ℝ) (ht : 0≤t) :
      ‖q t‖^2+2*ρ*(∫ s in (0:ℝ)..t, ‖r s‖^2) ≤
        2*(∫ s in (0:ℝ)..t, (inner ℂ (r s) (f s)).re) := by
    simpa using original_feedback_history_energy_H2 U J hc h0 ρ t hρ ht 0 q r f
      hq hq0 ho hr hf hr₂ hf₂ hG
  have hsq (p : ℝ) (hp : 0<p) (t : ℝ) (ht : 0≤t) :
      0≤2*p*(∫ s in (0:ℝ)..t, ‖r s‖^2)-2*(∫ s in (0:ℝ)..t, (inner ℂ (r s) (f s)).re)+
        (2*p)⁻¹*(∫ s in (0:ℝ)..t, ‖f s‖^2) := by
    rw [← feedback_complete_square_integrated p hp r f hr hf hr₂ hf₂]
    exact intervalIntegral.integral_nonneg ht (fun _ _=>by positivity)
  have hb (t : ℝ) (ht : 0≤t) : (∫ s in (0:ℝ)..t, ‖r s‖^2)≤‖f‖^2/ρ^2 := by
    have he := hsq (ρ/2) (by positivity) t ht
    rw [show 2*(ρ/2)=ρ by ring] at he
    have hsum : ρ*(∫ s in (0:ℝ)..t, ‖r s‖^2) ≤ ρ⁻¹*‖f‖^2 := by
      linarith only [he,hup t ht,sq_nonneg ‖q t‖,mul_le_mul_of_nonneg_left (hF t ht) (inv_nonneg.mpr hρ.le)]
    apply (le_div_iff₀ (by positivity : 0<ρ^2)).mpr
    have h₂ := mul_le_mul_of_nonneg_left hsum hρ.le
    rw [show ρ*(ρ⁻¹*‖f‖^2)=‖f‖^2 by rw [← mul_assoc,mul_inv_cancel₀ hρ.ne',one_mul]] at h₂
    nlinarith only [h₂]
  refine ⟨?_,?_⟩
  · intro t ht
    have he := hsq ρ hρ t ht
    have hqB : ‖q t‖^2≤(2*ρ)⁻¹*‖f‖^2 := by
      linarith only [he,hup t ht,mul_le_mul_of_nonneg_left (hF t ht)
        (inv_nonneg.mpr (show 0≤2*ρ by positivity))]
    apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [div_pow, Real.sq_sqrt (by positivity : 0≤2*ρ)]
    simpa [div_eq_mul_inv,mul_comm] using hqB
  obtain ⟨p,hp,he,hn⟩ := feedbackLp_of_uniform_sq_bound r hr hr₂ _ hb
  refine ⟨p,hp,he,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hρ.le)).mp
  rw [div_pow]
  exact hn

#print axioms original_feedback_zero_initial_H3
end MZFeedbackUnrestricted
