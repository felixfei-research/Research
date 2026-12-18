import MZFeedbackUniqueShiftDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem original_feedback_zero_initial_forced_H3
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ) (f : L2) :
    ∃ (q : ℝ →ᵇ H) (r : L2), Causal r ∧ OriginalFeedbackHistory U J ρ 0 f r q ∧
      ‖q‖≤‖f‖/Real.sqrt (2*ρ) ∧ ‖r‖≤‖f‖/ρ := by
  obtain ⟨q,r,hqr,hr₂⟩ := original_feedback_zero_initial_forced_unweight U J hU hc hu h0 ρ hρ f
  obtain ⟨hqb,p,hp,hpe,hpn⟩ := original_feedback_zero_initial_H3 hρ hc h0 hqr hr₂
  have hqr' : OriginalFeedbackHistory U J ρ 0 f p q :=
    hqr.readout_congr (feedback_lp_locally_integrable _) (Filter.EventuallyEq.symm hpe)
  let Q : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => q (max t 0))
    (hqr.1.comp (continuous_id.max continuous_const)) (‖f‖/Real.sqrt (2*ρ))
    (fun t => hqb (max t 0) (le_max_right _ _))
  have heq (t : ℝ) (ht : 0≤t) : Q t=q t := by
    change q (max t 0)=q t
    rw [max_eq_left ht]
  refine ⟨Q,p,hp,⟨Q.continuous,(heq 0 le_rfl).trans hqr'.2.1,hqr'.2.2.1,hqr'.2.2.2.1,
    (fun t=>hqr'.2.2.2.2.1 (max t 0)),?_⟩,BoundedContinuousFunction.norm_le_of_nonempty.mpr
    (fun t=>hqb (max t 0) (le_max_right _ _)),hpn⟩
  intro t ht
  have hqp : primitive (fun s => Q s+J (p s)) t = primitive (fun s => q s+J (p s)) t := by
    unfold primitive
    apply intervalIntegral.integral_congr
    intro s hs
    change Q s+J (p s) = q s+J (p s)
    rw [heq s ((show s∈Icc (0:ℝ) t by simpa [uIcc_of_le ht] using hs).1)]
  rw [hqp,heq t ht]
  exact hqr'.2.2.2.2.2 t ht

set_option maxHeartbeats 1200000 in
theorem original_feedback_initialized_H2_H3
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ)
    (g : H) (hg : J.toContinuousLinearMap.adjoint g=0) (F : L2) :
    ∃ (q₀ qF : ℝ →ᵇ H) (r₀ rF : L2),
      Causal r₀ ∧ Causal rF ∧
      OriginalFeedbackHistory U J ρ g 0 r₀ q₀ ∧ OriginalFeedbackHistory U J ρ 0 F rF qF ∧
      OriginalFeedbackHistory U J ρ g F (r₀+rF : L2) (q₀+qF : ℝ →ᵇ H) ∧
      ‖q₀‖≤‖g‖ ∧ ‖r₀‖≤‖g‖/Real.sqrt (2*ρ) ∧
      ‖qF‖≤‖F‖/Real.sqrt (2*ρ) ∧ ‖rF‖≤‖F‖/ρ ∧
      (∀ t≥0,
        ‖q₀ t+qF t‖^2 + 2*ρ*(∫ s in (0:ℝ)..t, ‖(r₀+rF : L2) s‖^2) ≤
          ‖g‖^2 + 2*(∫ s in (0:ℝ)..t, (inner ℂ ((r₀+rF : L2) s) (F s)).re)) ∧
      (∀ q : ℝ → H, ∀ r : ℝ → E, OriginalFeedbackHistory U J ρ g F r q →
        (∀ t≥0, q t=q₀ t+qF t) ∧ r=ᵐ[volume.restrict (Ioi 0)] (r₀+rF : L2)) := by
  obtain ⟨q₀,r₀,hC₀,h₀,hq₀,hr₀⟩ := original_feedback_arbitrary_initial_zero_input U J hU hc hu h0 ρ hρ g hg
  obtain ⟨qF,rF,hCF,hF,hqF,hrF⟩ := original_feedback_zero_initial_forced_H3 U J hU hc hu h0 ρ hρ F
  let p := r₀+rF
  let Q := q₀+qF
  have hA : OriginalFeedbackHistory U J ρ g F ((r₀ : ℝ → E)+(rF : ℝ → E))
      (Q : ℝ → H) := by simpa only [add_zero,zero_add] using h₀.add hF
  have hQ : OriginalFeedbackHistory U J ρ g F p Q :=
    hA.readout_congr (feedback_lp_locally_integrable p)
      ((Lp.coeFn_add r₀ rF).symm.filter_mono (ae_mono Measure.restrict_le_self))
  refine ⟨q₀,qF,r₀,rF,hC₀,hCF,h₀,hF,hQ,hq₀,hr₀,hqF,hrF,?_,?_⟩
  · intro t ht
    exact original_feedback_history_energy_H2 U J hc h0 ρ t hρ ht g Q p F
      hQ.1 hQ.2.1 hQ.2.2.2.2.1 hQ.2.2.1 hQ.2.2.2.1
      (feedback_lp_square_locally_integrable p) (feedback_lp_square_locally_integrable F)
      hQ.2.2.2.2.2
  · intro q r h
    exact h.unique hρ hc h0 hQ

#print axioms original_feedback_initialized_H2_H3
end MZResidue
