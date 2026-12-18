import MZFeedbackForcedOperatorsDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem OriginalFeedbackHistory.continuous_graph_pair
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g : H} {F r : ℝ → E} {q : ℝ → H} (h : OriginalFeedbackHistory U J ρ g F r q) :
    Continuous (fun t => (primitive (fun s=>q s+J (r s)) t,
      q t-g+J ((ρ:ℂ) • primitive r t-primitive F t))) := by
  have hC := actual_graph_history_graph_norm_continuous J ρ q r F h.1 h.2.2.1 h.2.2.2.1
  convert hC.fst.prodMk (hC.snd.sub continuous_const) using 1
  funext t
  congr 1
  change q t-g+J ((ρ:ℂ) • primitive r t-primitive F t) =
    q t+J ((ρ:ℂ) • primitive r t-primitive F t)-g
  abel

set_option maxHeartbeats 1400000 in
theorem original_feedback_causal_on_finite_prefix
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ} (hρ : 0<ρ)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v)
    {g : H} {F G r₀ r₁ : ℝ → E} {q₀ q₁ : ℝ → H}
    (h₀ : OriginalFeedbackHistory U J ρ g F r₀ q₀)
    (h₁ : OriginalFeedbackHistory U J ρ g G r₁ q₁)
    (hr₀ : LocallyIntegrable (fun s=>‖r₀ s‖^2) volume)
    (hr₁ : LocallyIntegrable (fun s=>‖r₁ s‖^2) volume)
    (hF : LocallyIntegrable (fun s=>‖F s‖^2) volume)
    (hG : LocallyIntegrable (fun s=>‖G s‖^2) volume)
    (T : ℝ) (hT : 0≤T) (hEq : F=ᵐ[volume.restrict (Ioc 0 T)] G) :
    (∀ t∈Icc 0 T,q₀ t=q₁ t) ∧ r₀=ᵐ[volume.restrict (Ioc 0 T)] r₁ := by
  let q := q₀-q₁
  let r := r₀-r₁
  let f := F-G
  have H : OriginalFeedbackHistory U J ρ 0 f r q := by simpa only [sub_self] using h₀.sub h₁
  have hR : LocallyIntegrable (fun s=>‖r s‖^2) volume := by
    simpa only [one_smul] using feedback_sq_local r₀ r₁ h₀.2.2.1 h₁.2.2.1 hr₀ hr₁ 1
  have hW : LocallyIntegrable (fun s=>‖f s‖^2) volume := by
    simpa only [one_smul] using feedback_sq_local F G h₀.2.2.2.1 h₁.2.2.2.1 hF hG 1
  have hE (t : ℝ) (ht : t∈Icc 0 T) :
      ‖q t‖^2+2*ρ*(∫ s in (0:ℝ)..t, ‖r s‖^2)≤0 := by
    have he := original_feedback_history_energy_H2 U J hc h0 ρ t hρ ht.1 0 q r f
      H.1 H.2.1 H.2.2.2.2.1 H.2.2.1 H.2.2.2.1 hR hW H.2.2.2.2.2
    have hz : (∫ s in (0:ℝ)..t, (inner ℂ (r s) (f s)).re)=0 := by
      rw [intervalIntegral.integral_of_le ht.1]
      trans ∫ s in Ioc (0:ℝ) t,(0:ℝ)
      · apply integral_congr_ae
        filter_upwards [hEq.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))]
          with s hs
        simp [f,hs]
      · exact integral_zero _ _
    simpa [hz] using he
  refine ⟨?_,?_⟩
  · intro t ht
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hI : 0≤∫ s in (0:ℝ)..t, ‖r s‖^2 := intervalIntegral.integral_nonneg ht.1 (fun _ _=>sq_nonneg _)
    change ‖q t‖=0
    nlinarith only [hE t ht,mul_nonneg (show 0≤2*ρ by positivity) hI,norm_nonneg (q t)]
  · have he := hE T ⟨hT,le_rfl⟩
    have hi : 0≤∫ s in (0:ℝ)..T, ‖r s‖^2 :=
      intervalIntegral.integral_nonneg hT (fun _ _=>sq_nonneg _)
    have hz : (∫ s in (0:ℝ)..T, ‖r s‖^2)=0 := by
      apply le_antisymm _ hi
      apply (nonpos_of_mul_nonpos_left ?_ (show 0<2*ρ by positivity))
      linarith only [he,sq_nonneg ‖q T‖]
    rw [intervalIntegral.integral_of_le hT] at hz
    have hri : IntegrableOn (fun s=>‖r s‖^2) (Ioc 0 T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (locInt_interval _ hR 0 T)
    have hZ := (integral_eq_zero_iff_of_nonneg (fun s=>sq_nonneg ‖r s‖) hri).mp hz
    filter_upwards [hZ] with s hs
    have hs' : ‖r s‖=0 := by simpa using hs
    exact sub_eq_zero.mp (norm_eq_zero.mp hs')

set_option maxHeartbeats 1600000 in
theorem original_feedback_lemma41
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ (S : ℝ → FeedbackState J →L[ℂ] FeedbackState J)
      (C : L2 →L[ℂ] (ℝ →ᵇ H)) (R : L2 →L[ℂ] L2),
      (∀ t, ‖S t‖≤1) ∧ (∀ g, Continuous (fun t=>S t g)) ∧ (∀ g,S 0 g=g) ∧
      (∀ t≥0,∀ s≥0,∀ g,S t (S s g)=S (t+s) g) ∧
      ‖C‖≤(Real.sqrt (2*ρ))⁻¹ ∧ ‖R‖≤ρ⁻¹ ∧
      (∀ f, Causal (R f) ∧ OriginalFeedbackHistory U J ρ 0 f (R f) (C f)) ∧
      ∀ g : FeedbackState J, ∃ r₀ : L2, Causal r₀ ∧ ‖r₀‖≤‖(g:H)‖/Real.sqrt (2*ρ) ∧
        OriginalFeedbackHistory U J ρ (g:H) 0 r₀ (fun t=>(S t g:H)) ∧
        ∀ f : L2, let q := fun t => (S t g : H)+C f t
          let r := r₀+R f
          OriginalFeedbackHistory U J ρ (g:H) f r q ∧
          Continuous (fun t => (primitive (fun s=>q s+J (r s)) t,
            q t-(g:H)+J ((ρ:ℂ) • primitive (r : ℝ → E) t-primitive (f : ℝ → E) t))) ∧
          (∀ t≥0, ‖q t‖^2+2*ρ*(∫ s in (0:ℝ)..t, ‖r s‖^2)≤
            ‖(g:H)‖^2+2*(∫ s in (0:ℝ)..t, (inner ℂ (r s) (f s)).re)) ∧
          (∀ q' : ℝ → H,∀ r' : ℝ → E, OriginalFeedbackHistory U J ρ (g:H) f r' q' →
            (∀ t≥0,q' t=q t) ∧ r'=ᵐ[volume.restrict (Ioi 0)] (r : ℝ → E)) := by
  obtain ⟨S,hS,hSC,hS0,hSS,hInit⟩ :=
    original_feedback_hidden_contraction_semigroup U J hU hc hu h0 ρ hρ
  obtain ⟨C,R,hC,hR,hForce⟩ :=
    original_feedback_forced_continuous_linear_H3 U J hU hc hu h0 ρ hρ
  refine ⟨S,C,R,hS,hSC,hS0,hSS,hC,hR,hForce,?_⟩
  intro g
  obtain ⟨r₀,hrC,hrN,hG⟩ := hInit g
  refine ⟨r₀,hrC,hrN,hG,?_⟩
  intro f
  let q := fun t => (S t g : H)+C f t
  let r := r₀+R f
  have hSum : OriginalFeedbackHistory U J ρ (g:H) f ((r₀ : ℝ → E)+(R f : ℝ → E)) q := by
    simpa only [add_zero,zero_add] using hG.add (hForce f).2
  have h : OriginalFeedbackHistory U J ρ (g:H) f r q :=
    hSum.readout_congr (feedback_lp_locally_integrable r)
      ((Lp.coeFn_add r₀ (R f)).symm.filter_mono (ae_mono Measure.restrict_le_self))
  refine ⟨h,h.continuous_graph_pair,?_,?_⟩
  · intro t ht
    exact original_feedback_history_energy_H2 U J hc h0 ρ t hρ ht (g:H) q r f h.1 h.2.1
      h.2.2.2.2.1 h.2.2.1 h.2.2.2.1 (feedback_lp_square_locally_integrable r)
      (feedback_lp_square_locally_integrable f) h.2.2.2.2.2
  · intro q' r' h'
    exact h'.unique hρ hc h0 h

#print axioms original_feedback_causal_on_finite_prefix
#print axioms original_feedback_lemma41
end MZResidue
