import MZObservedH4ForwardDraft
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

set_option maxHeartbeats 1500000 in
theorem observed_H4_ambient_solves
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ T : ℝ) (hρ : 0<ρ) (hT : 0<T) (a : H)
    (q₀ qF : ℝ → H) (r₀ rF F : ℝ → E)
    (hInit : OriginalFeedbackHistory U J ρ (feedbackOrthogonalProjection J a) 0 r₀ q₀)
    (hForce : OriginalFeedbackHistoryOn U J ρ T 0 F rF qF) :
    let u := fun t=>J.toContinuousLinearMap.adjoint (primitive (feedbackOrbit U a) t)
    (∀ t∈Icc 0 T, primitive F t=t • J.toContinuousLinearMap.adjoint a+
      (ρ:ℂ) • primitive u t-u t) →
    u=ᵐ[volume.restrict (Ioc 0 T)] (primitive r₀+rF) := by
  let j := J.toContinuousLinearMap
  let p := j.adjoint
  let Q := feedbackOrthogonalProjection J
  let X := primitive (feedbackOrbit U a)
  let u := fun t => p (X t)
  let v := fun t => Q (X t)
  let q := v-primitive q₀
  let r := u-primitive r₀
  change (∀ t∈Icc 0 T, primitive F t=t • p a+(ρ:ℂ) • primitive u t-u t) →
    u=ᵐ[volume.restrict (Ioc 0 T)] (primitive r₀+rF)
  intro hInput
  have hX := locallyIntegrable_continuous_primitive _ (feedbackOrbit_continuous U hU a).locallyIntegrable
  have huC : Continuous u := p.continuous.comp hX
  have hvC : Continuous v := Q.continuous.comp hX
  have hq₀ := locallyIntegrable_continuous_primitive _ hInit.1.locallyIntegrable
  have hr₀ := locallyIntegrable_continuous_primitive _ hInit.2.2.1
  have hq : Continuous q := hvC.sub hq₀
  have hr : Continuous r := huC.sub hr₀
  have hsub (t : ℝ) : v t+j (u t)=X t := by
    change X t-j (p (X t))+j (p (X t))=X t
    abel
  have hCand : OriginalFeedbackHistoryOn U J ρ T 0 F r q := by
    refine ⟨hq,?_,hr.locallyIntegrable,hForce.2.2.2.1,?_,?_⟩
    · change Q (primitive (feedbackOrbit U a) 0)-primitive q₀ 0=0
      simp [primitive]
    · intro t
      change p (Q (X t)-primitive q₀ t)=0
      have he : p (primitive q₀ t)=0 := by
        rw [← feedback_primitive_CLM p _ hInit.1.locallyIntegrable]
        rw [show (fun s=>p (q₀ s))=(fun _ : ℝ => (0:E)) from funext hInit.2.2.2.2.1]
        simp [primitive]
      rw [map_sub,feedbackOrthogonalProjection_orthogonal J,he,sub_zero]
    · intro t ht
      have hA := feedback_ambient_second_primitive_graph U hU hc hu h0 a t ht.1
      have hS := feedback_integrated_initial_source_graph U J hU hc hu h0 ρ hInit t ht.1
      have hL := generatorGraph_sub_smul U hA hS (1:ℝ)
      rw [one_smul,one_smul] at hL
      have hx (s : ℝ) : q s+j (r s)=X s-(primitive q₀ s+j (primitive r₀ s)) := by
        change v s-primitive q₀ s+j (u s-primitive r₀ s)=_
        rw [map_sub,← hsub s]
        abel
      have hxI : primitive (fun s=>q s+J (r s)) t=
          primitive X t-primitive (fun s=>primitive q₀ s+J (primitive r₀ s)) t := by
        rw [show (fun s=>q s+J (r s))=X-(fun s=>primitive q₀ s+j (primitive r₀ s)) from funext hx]
        exact feedback_primitive_sub_loc _ _ hX.locallyIntegrable
          ((hq₀.add (j.continuous.comp hr₀)).locallyIntegrable) _
      have hyI : q t-0+j ((ρ:ℂ) • primitive r t-primitive F t) =
          (X t-t • a)-(primitive q₀ t-t • Q a+j ((ρ:ℂ) • primitive (primitive r₀) t)) := by
        have hp : primitive r t = primitive u t-primitive (primitive r₀) t :=
          feedback_primitive_sub_loc _ _ huC.locallyIntegrable hr₀.locallyIntegrable t
        have htA : t • a=t • Q a+j (t • p a) := by
          rw [ContinuousLinearMap.map_smul_of_tower,←smul_add]
          congr 1
          change a=a-j (p a)+j (p a)
          abel
        have he : (ρ:ℂ) • primitive r t-primitive F t =
          u t-t • p a-(ρ:ℂ) • primitive (primitive r₀) t := by
          rw [hp,smul_sub,hInput t ht]
          change _ - (t • p a+_ -u t)=_
          abel
        rw [sub_zero,he,map_sub,map_sub,htA,←hsub t]
        change v t-primitive q₀ t+(j (u t)-j (t • p a)-j ((ρ:ℂ) • primitive (primitive r₀) t))=_
        abel
      rw [hxI]
      change InGeneratorGraph U _ (q t-0+j ((ρ:ℂ) • primitive r t-primitive F t))
      rw [hyI]
      exact hL
  have he := (hCand.unique hρ hT hc h0 hForce).2
  filter_upwards [he] with t ht
  change u t=primitive r₀ t+rF t
  change u t-primitive r₀ t=rF t at ht
  rw [← ht]
  abel

#print axioms observed_H4_ambient_solves
end MZResidue
