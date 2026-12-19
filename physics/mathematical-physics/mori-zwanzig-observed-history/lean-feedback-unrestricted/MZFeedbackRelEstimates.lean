import MZFeedbackClosedRelation
import MZFeedbackUnrestrictedBounds

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L2" => Lp E 2 (volume : Measure ℝ)
local notation "BC" => ℝ →ᵇ H

theorem FeedbackRel.history {L : H →ₗ.[ℂ] H} {U : ℝ → H →L[ℂ] H}
    (hgen : MZRawDyson.GeneratedBy L U) {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g : H} {F r : L2} {q : BC} (h : FeedbackRel L J ρ g F q r) :
    OriginalFeedbackHistory U J ρ g F r q := by
  refine ⟨q.continuous,h.1,lp_locally_integrable r,lp_locally_integrable F,h.2.1,?_⟩
  intro t ht
  let j := J.toContinuousLinearMap
  have hi : IntervalIntegrable (fun s => j (r s)) volume 0 t := intervalIntegrable_iff.mpr
    (j.integrable_comp (intervalIntegrable_iff.mp (locInt_interval _ (lp_locally_integrable r) 0 t)))
  have he : MZRaw.prim (fun s => q s+J (r s)) t =
      MZRaw.prim (q : ℝ → H) t+J (MZRaw.prim (r : ℝ → E) t) := by
    unfold MZRaw.prim
    change (∫ s in (0:ℝ)..t,q s+j (r s))=(∫ s in (0:ℝ)..t,q s)+j (∫ s in (0:ℝ)..t,r s)
    rw [intervalIntegral.integral_add (q.continuous.intervalIntegrable _ _) hi]
    rw [j.intervalIntegral_comp_comm (locInt_interval _ (lp_locally_integrable r) 0 t)]
  show MZResidue.InGeneratorGraph U _ _
  apply (hgen _ _).mp
  have hh := h.2.2.2 t ht
  rw [bcfPrimitive_apply t ht,l2Primitive_apply t ht,l2Primitive_apply t ht] at hh
  rwa [he]

theorem FeedbackRel.sub {L : H →ₗ.[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g g' : H} {F F' r r' : L2} {q q' : BC}
    (h : FeedbackRel L J ρ g F q r) (h' : FeedbackRel L J ρ g' F' q' r') :
    FeedbackRel L J ρ (g-g') (F-F') (q-q') (r-r') := by
  refine ⟨by simp [h.1,h'.1],fun t=>by simp [h.2.1 t,h'.2.1 t],?_,?_⟩
  · filter_upwards [Lp.coeFn_sub r r',h.2.2.1,h'.2.2.1] with s he h₁ h₂ hs
    rw [he]
    simp [h₁ hs,h₂ hs]
  · intro t ht
    have hh := L.graph.sub_mem (h.2.2.2 t ht) (h'.2.2.2 t ht)
    convert hh using 1
    apply Prod.ext
    · simp
      abel
    · simp only [Prod.snd_sub, BoundedContinuousFunction.sub_apply, map_sub,smul_sub]
      abel

theorem causal_ext_of_positive {p q : L2} (hp : Causal p) (hq : Causal q)
    (h : p =ᵐ[volume.restrict (Ioi (0:ℝ))] q) : p=q := by
  apply Lp.ext
  have h0 : ∀ᵐ t : ℝ ∂volume,t≠0 := by rw [ae_iff]; simp
  have hpos := (ae_restrict_iff' measurableSet_Ioi).mp h
  filter_upwards [hp,hq,hpos,h0] with t hp hq he ht
  rcases ht.lt_or_gt with ht | ht
  · rw [hp ht,hq ht]
  · exact he ht

theorem FeedbackRel.zero_initial_bounds {L : H →ₗ.[ℂ] H} {U : ℝ → H →L[ℂ] H}
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ x,‖U t x‖≤‖x‖) {J : E →ₗᵢ[ℂ] H} {ρ : ℝ} (hρ : 0<ρ)
    {F r : L2} {q : BC} (h : FeedbackRel L J ρ 0 F q r) :
    (∀ t≥0,‖q t‖≤‖F‖/Real.sqrt (2*ρ)) ∧ ‖r‖≤‖F‖/ρ := by
  obtain ⟨hb,p,hp,hpr,hpn⟩ := original_feedback_zero_initial_H3 hρ hc hU.2.1
    (h.history hgen) (feedback_lp_square_locally_integrable r)
  exact ⟨hb,by rwa [←causal_ext_of_positive hp h.2.2.1 hpr]⟩

theorem FeedbackRel.zero_forcing_bounds {L : H →ₗ.[ℂ] H} {U : ℝ → H →L[ℂ] H}
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ x,‖U t x‖≤‖x‖) {J : E →ₗᵢ[ℂ] H} {ρ : ℝ} (hρ : 0<ρ)
    {g : H} {r : L2} {q : BC} (h : FeedbackRel L J ρ g (0:L2) q r) :
    (∀ t≥0,‖q t‖≤‖g‖) ∧ ‖r‖≤‖g‖/Real.sqrt (2*ρ) := by
  have he := h.history hgen
  have hzero : ((0:L2):ℝ → E) =ᵐ[volume] 0 := Lp.coeFn_zero E 2 volume
  have he' : OriginalFeedbackHistory U J ρ g 0 r q := he.force_primitive_congr locallyIntegrable_zero
    (fun t ht => intervalIntegral.integral_congr_ae
      (hzero.mono (fun _ hs _ => hs)))
  have hB (t : ℝ) (ht : 0≤t) : ‖q t‖^2+2*ρ*(∫ s in (0:ℝ)..t, ‖r s‖^2)≤‖g‖^2 := by
    simpa using original_feedback_history_energy_H2 U J hc hU.2.1 ρ t hρ ht g q r 0
      he'.1 he'.2.1 he'.2.2.2.2.1 (lp_locally_integrable r) locallyIntegrable_zero
      (feedback_lp_square_locally_integrable r) (by simpa only [Pi.zero_apply,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] using
        (locallyIntegrable_zero : LocallyIntegrable (0 : ℝ → ℝ) volume)) he'.2.2.2.2.2
  have hI (t : ℝ) (ht : 0≤t) : 0≤∫ s in (0:ℝ)..t, ‖r s‖^2 :=
    intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)
  refine ⟨?_,?_⟩
  · intro t ht
    have hbq : ‖q t‖^2≤‖g‖^2 := by
      linarith only [hB t ht,mul_nonneg (show 0≤2*ρ by positivity) (hI t ht)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hbq
  have hb (t : ℝ) (ht : 0≤t) : (∫ s in (0:ℝ)..t, ‖r s‖^2)≤‖g‖^2/(2*ρ) := by
    apply (le_div_iff₀ (show 0<2*ρ by positivity)).mpr
    linarith only [hB t ht,sq_nonneg ‖q t‖]
  obtain ⟨p,hp,heq,hn⟩ := feedbackLp_of_uniform_sq_bound r (lp_locally_integrable r)
    (feedback_lp_square_locally_integrable r) (‖g‖^2/(2*ρ)) hb
  rw [causal_ext_of_positive hp h.2.2.1 heq] at hn
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤‖g‖/Real.sqrt (2*ρ))).mp
  rwa [div_pow, Real.sq_sqrt (by positivity : 0≤2*ρ)]

end MZFeedbackUnrestricted
