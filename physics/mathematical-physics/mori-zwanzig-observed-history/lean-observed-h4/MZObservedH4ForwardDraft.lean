import MZObservedIntegratedSourceDraft
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

omit [CompleteSpace H] in
theorem generatorGraph_add (U : ℝ → H →L[ℂ] H) {x y z w : H}
    (h₁ : InGeneratorGraph U x y) (h₂ : InGeneratorGraph U z w) :
    InGeneratorGraph U (x+z) (y+w) := by
  unfold InGeneratorGraph at *
  convert h₁.add h₂ using 1
  ext t
  simp only [map_add,Pi.add_apply]

theorem feedback_primitive_congr_window {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] {r s : ℝ → A} {T t : ℝ}
    (h : r =ᵐ[volume.restrict (Ioc 0 T)] s) (ht : t∈Icc 0 T) :
    primitive r t=primitive s t := by
  unfold primitive
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (h.filter_mono
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)))

set_option maxHeartbeats 1400000 in
theorem observed_H4_matches_ambient
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ T : ℝ) (hT : 0<T) (a : H)
    (q₀ qF : ℝ → H) (r₀ rF F u : ℝ → E) (huC : Continuous u)
    (hInit : OriginalFeedbackHistory U J ρ (feedbackOrthogonalProjection J a) 0 r₀ q₀)
    (hForce : OriginalFeedbackHistoryOn U J ρ T 0 F rF qF)
    (hInput : ∀ t∈Icc 0 T, primitive F t=t • J.toContinuousLinearMap.adjoint a+
      (ρ:ℂ) • primitive u t-u t)
    (hH4 : u=ᵐ[volume.restrict (Ioc 0 T)] (primitive r₀+rF)) :
    ∀ t∈Icc 0 T, u t=J.toContinuousLinearMap.adjoint (primitive (feedbackOrbit U a) t) := by
  let j := J.toContinuousLinearMap
  let p := j.adjoint
  let Q := feedbackOrthogonalProjection J
  let q := primitive q₀+qF
  let x := fun s=>q s+j (u s)
  have hQ : Continuous q :=
    (locallyIntegrable_continuous_primitive _ hInit.1.locallyIntegrable).add hForce.1
  have hx : Continuous x := hQ.add (j.continuous.comp huC)
  have hu₀ := locallyIntegrable_continuous_primitive r₀ hInit.2.2.1
  have hq₀ := locallyIntegrable_continuous_primitive q₀ hInit.1.locallyIntegrable
  have hp (t : ℝ) (ht : t∈Icc 0 T) :
      primitive u t=primitive (primitive r₀) t+primitive rF t := by
    rw [feedback_primitive_congr_window hH4 ht,
      feedback_primitive_add_loc _ _ hu₀.locallyIntegrable hForce.2.2.1]
  have hLift (t : ℝ) (ht : t∈Icc 0 T) : InGeneratorGraph U (primitive x t) (x t-t • a) := by
    have h1 := feedback_integrated_initial_source_graph U J hU hc hu h0 ρ hInit t ht.1
    have h2 := hForce.2.2.2.2.2 t ht
    have hQi (b : ℝ → E) (hb : LocallyIntegrable b volume) : IntegrableOn b (Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (locInt_interval b hb 0 t)
    rw [primitive_add_observed J t ht.1 (primitive q₀) (primitive r₀) hq₀
      (hQi _ hu₀.locallyIntegrable)] at h1
    rw [primitive_add_observed J t ht.1 qF rF hForce.1 (hQi _ hForce.2.2.1)] at h2
    have h3 := generatorGraph_add U h1 h2
    have hX : primitive x t =
        (primitive (primitive q₀) t+j (primitive (primitive r₀) t))+
        (primitive qF t+j (primitive rF t)) := by
      change primitive (fun s=>q s+J (u s)) t=_
      rw [primitive_add_observed J t ht.1 q u hQ (hQi _ huC.locallyIntegrable),hp t ht]
      have he : primitive q t=primitive (primitive q₀) t+primitive qF t :=
        feedback_primitive_add_loc _ _ hq₀.locallyIntegrable hForce.1.locallyIntegrable _
      rw [he,map_add]
      abel
    rw [hX]
    have hR : (ρ:ℂ) • primitive (primitive r₀) t+((ρ:ℂ) • primitive rF t-primitive F t) =
        u t-t • p a := by
      rw [← add_sub_assoc,← smul_add,← hp t ht,hInput t ht]
      change _ - (t • p a + _ - u t)=_
      abel
    have hY : x t-t • a = (primitive q₀ t-t • Q a+j ((ρ:ℂ) • primitive (primitive r₀) t))+
       (qF t-0+j ((ρ:ℂ) • primitive rF t-primitive F t)) := by
      have hQa : Q a + j (p a)=a := by
        change a-j (p a)+j (p a)=a
        abel
      have hQa' : t • a=t • Q a+j (t • p a) := by
        rw [ContinuousLinearMap.map_smul_of_tower,←smul_add,hQa]
      change (primitive q₀ t+qF t+j (u t))-t • a=_
      have hhJ : j (u t)-j (t • p a)=j ((ρ:ℂ) • primitive (primitive r₀) t+
        ((ρ:ℂ) • primitive rF t-primitive F t)) := by rw [hR,map_sub]
      rw [map_add] at hhJ
      rw [hQa',sub_zero]
      calc
        _ = primitive q₀ t-t • Q a+qF t+(j (u t)-j (t • p a)) := by abel
        _ = _ := by rw [hhJ]; abel
    rw [hY]
    exact h3
  have hX := observed_primitive_Cauchy_unique U hU hc hu h0 a x hx T hT hLift
  intro t ht
  have hq (s : ℝ) : p (q s)=0 := by
    change p (primitive q₀ s+qF s)=0
    have h0p : p (primitive q₀ s)=0 := by
      rw [←feedback_primitive_CLM p _ hInit.1.locallyIntegrable]
      rw [show (fun t=>p (q₀ t))=(fun _ : ℝ => (0:E)) from funext hInit.2.2.2.2.1]
      simp [primitive]
    rw [map_add,h0p,hForce.2.2.2.2.1,add_zero]
  have he := congrArg p (hX t ht)
  change p (q t+j (u t))=p (primitive (feedbackOrbit U a) t) at he
  rw [map_add,hq t,zero_add] at he
  change p (J (u t))=_ at he
  rwa [feedback_adjoint_isometry_left] at he

#print axioms observed_H4_matches_ambient
end MZResidue
