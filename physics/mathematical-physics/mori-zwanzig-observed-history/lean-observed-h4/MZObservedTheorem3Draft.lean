import MZObservedH4DataDraft
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

/-- On the time window, a Sobolev history with initial value zero is represented by the
primitive of its square-integrable derivative. The equation and forcing are a.e. identities. -/
def ObservedH4Solution (ρ T : ℝ) (pa : E) (r₀ : L2) (R : L2 →L[ℂ] L2)
    (u : ℝ → E) (d F : L2) : Prop :=
  Continuous u ∧ (∀ t∈Icc 0 T, u t=primitive (d : ℝ → E) t) ∧
    ((F : ℝ → E)=ᵐ[volume.restrict (Ioc 0 T)] (fun s=>pa+(ρ:ℂ) • u s-d s)) ∧
    (u=ᵐ[volume.restrict (Ioc 0 T)] (primitive (r₀ : ℝ → E)+(R F : ℝ → E)))

omit [DecidableEq I] in
theorem original_feedback_zero_history
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H) (ρ : ℝ) :
    OriginalFeedbackHistory U J ρ 0 0 0 0 := by
  refine ⟨continuous_const,rfl,locallyIntegrable_zero,locallyIntegrable_zero,by simp,?_⟩
  intro t ht
  simp [primitive,InGeneratorGraph,hasDerivWithinAt_const]

set_option maxHeartbeats 1700000 in
theorem exact_observed_evolution_H4
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ (S : ℝ → FeedbackState J →L[ℂ] FeedbackState J)
      (C : L2 →L[ℂ] (ℝ →ᵇ H)) (R : L2 →L[ℂ] L2),
      ‖R‖≤ρ⁻¹ ∧
      (∀ f, Causal (R f) ∧ OriginalFeedbackHistory U J ρ 0 f (R f) (C f)) ∧
      (∀ f F : L2, ∀ T≥0, (f : ℝ → E)=ᵐ[volume.restrict (Ioc 0 T)] F →
        (R f : ℝ → E)=ᵐ[volume.restrict (Ioc 0 T)] (R F : ℝ → E)) ∧
      ∀ a : H, ∃ r₀ : L2, Causal r₀ ∧
        OriginalFeedbackHistory U J ρ (feedbackOrthogonalProjection J a) 0 r₀
          (fun t => (S t ⟨feedbackOrthogonalProjection J a,
            feedbackOrthogonalProjection_orthogonal J a⟩ : H)) ∧
        (a ∈ Set.range J → r₀=0) ∧
        ∀ T>0, let p := J.toContinuousLinearMap.adjoint
          let u := fun t=>p (primitive (feedbackOrbit U a) t)
          (∃ d F : L2, ObservedH4Solution ρ T (p a) r₀ R u d F) ∧
          (∀ t≥0, HasDerivAt u (p (U t a)) t) ∧
          ∀ u' : ℝ → E, ∀ d F : L2, ObservedH4Solution ρ T (p a) r₀ R u' d F →
            ∀ t∈Icc 0 T, u' t=u t := by
  obtain ⟨S,C,R,_,_,_,_,_,hR,hForced,hInit⟩ := original_feedback_lemma41 U J hU hc hu h0 ρ hρ
  refine ⟨S,C,R,hR,hForced,?_,?_⟩
  · intro f F T hT he
    exact (original_feedback_causal_on_finite_prefix hρ hc h0 (hForced f).2 (hForced F).2
      (feedback_lp_square_locally_integrable _) (feedback_lp_square_locally_integrable _)
      (feedback_lp_square_locally_integrable _) (feedback_lp_square_locally_integrable _) T hT he).2
  intro a
  let p := J.toContinuousLinearMap.adjoint
  let g : FeedbackState J := ⟨feedbackOrthogonalProjection J a,feedbackOrthogonalProjection_orthogonal J a⟩
  let q₀ := fun t => (S t g : H)
  obtain ⟨r₀,hrC,_,hg,_⟩ := hInit g
  have hInit' : OriginalFeedbackHistory U J ρ (feedbackOrthogonalProjection J a) 0 r₀ q₀ := hg
  refine ⟨r₀,hrC,hInit',?_,?_⟩
  · rintro ⟨v,rfl⟩
    have he : feedbackOrthogonalProjection J (J v)=0 := by
      change J v-J (p (J v))=0
      rw [feedback_adjoint_isometry_left,sub_self]
    have ho : OriginalFeedbackHistory U J ρ 0 0 r₀ (fun t=>(S t
        ⟨feedbackOrthogonalProjection J (J v),feedbackOrthogonalProjection_orthogonal J (J v)⟩ : H)) := by
      exact he ▸ hInit'
    apply feedback_causal_L2_ext hrC (by simp [Causal])
    exact ((ho.unique hρ hc h0 (original_feedback_zero_history U J ρ)).2).trans
      ((Lp.coeFn_zero E 2 (volume : Measure ℝ)).symm.filter_mono (ae_mono Measure.restrict_le_self))
  intro T hT
  let u := fun t=>p (primitive (feedbackOrbit U a) t)
  obtain ⟨d,F,huC,huD,hd,hF⟩ := observed_ambient_window_data U J hU ρ T a
  have hInput := feedback_primitive_H4_input (p a) ρ T u huC d F hd hF
  have hForce' := ((hForced F).2).on_horizon T
  have hEq := observed_H4_ambient_solves U J hU hc hu h0 ρ T hρ hT a q₀ (C F) r₀ (R F) F
    hInit' hForce' hInput
  refine ⟨⟨d,F,huC,hd,hF,hEq⟩,?_,?_⟩
  · intro t ht
    simpa only [feedbackOrbit,max_eq_left ht] using huD t
  · intro u' d' F' hh
    obtain ⟨hu',hd',hF',hEq'⟩ := hh
    exact observed_H4_matches_ambient U J hU hc hu h0 ρ T hT a q₀ (C F') r₀ (R F') F' u' hu'
      hInit' (((hForced F').2).on_horizon T)
      (feedback_primitive_H4_input (p a) ρ T u' hu' d' F' hd' hF') hEq'

theorem observed_H4_window_iff_actual
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ T : ℝ) (hρ : 0<ρ) (hT : 0<T) (a : H)
    (q₀ qF : ℝ → H) (r₀ rF : ℝ → E) (d F : L2) (u : ℝ → E) (huC : Continuous u)
    (hD : ∀ t∈Icc 0 T, u t=primitive (d : ℝ → E) t)
    (hF : (F : ℝ → E)=ᵐ[volume.restrict (Ioc 0 T)]
      (fun s=>J.toContinuousLinearMap.adjoint a+(ρ:ℂ) • u s-d s))
    (hInit : OriginalFeedbackHistory U J ρ (feedbackOrthogonalProjection J a) 0 r₀ q₀)
    (hForce : OriginalFeedbackHistoryOn U J ρ T 0 F rF qF) :
    (u=ᵐ[volume.restrict (Ioc 0 T)] (primitive r₀+rF)) ↔
    (∀ t∈Icc 0 T, u t=J.toContinuousLinearMap.adjoint (primitive (feedbackOrbit U a) t)) := by
  let p := J.toContinuousLinearMap.adjoint
  let uₐ := fun t=>p (primitive (feedbackOrbit U a) t)
  have hInput := feedback_primitive_H4_input (p a) ρ T u huC d F hD hF
  refine ⟨observed_H4_matches_ambient U J hU hc hu h0 ρ T hT a q₀ qF r₀ rF F u huC
    hInit hForce hInput,?_⟩
  intro he
  have hEq : u=ᵐ[volume.restrict (Ioc 0 T)] uₐ := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with t ht
    exact he t (Ioc_subset_Icc_self ht)
  have hEq' := observed_H4_ambient_solves U J hU hc hu h0 ρ T hρ hT a q₀ qF r₀ rF F hInit hForce
    (fun t ht => by
      change primitive (F : ℝ → E) t=t • p a+(ρ:ℂ) • primitive uₐ t-uₐ t
      rw [← feedback_primitive_congr_window hEq ht,←(show u t=uₐ t from he t ht)]
      exact hInput t ht)
  exact hEq.trans hEq'

#print axioms observed_H4_window_iff_actual
#print axioms exact_observed_evolution_H4
end MZResidue
