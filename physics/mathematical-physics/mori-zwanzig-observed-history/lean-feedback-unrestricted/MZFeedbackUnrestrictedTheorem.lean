import MZFeedbackOperators

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
local notation "KF" => Lp (Kᗮ : Type _) 2 (volume : Measure ℝ)
local notation "BC" => ℝ →ᵇ H

set_option maxHeartbeats 1800000 in
/-- Actual graph-feedback H.1–H.3 for arbitrary closed subspaces of a Hilbert space.
No finite dimension, given response, given ambient resolvent, or given feedback generator. -/
theorem original_unrestricted_feedback
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ (S : ℝ → K →L[ℂ] K) (C : CausalSpace (Kᗮ : Type _) →L[ℂ] BC)
      (R : CausalSpace (Kᗮ : Type _) →L[ℂ] KF),
      MZRawDyson.SemigroupOnPositive S ∧ (∀ t≥0,∀ x, ‖S t x‖≤‖x‖) ∧
      ‖C‖≤(Real.sqrt (2*ρ))⁻¹ ∧ ‖R‖≤ρ⁻¹ ∧
      (∀ F : CausalSpace (Kᗮ : Type _), FeedbackRel L (J K) ρ 0 F (C F) (R F)) ∧
      ∀ g : K, ∃ q₀ : BC, ∃ r₀ : KF,
        (∀ t≥0,q₀ t=(S t g:H)) ∧ ‖r₀‖≤‖g‖/Real.sqrt (2*ρ) ∧
        FeedbackRel L (J K) ρ (g:H) 0 q₀ r₀ ∧
        ∀ F : CausalSpace (Kᗮ : Type _),
          let q := q₀+C F
          let r := r₀+R F
          FeedbackRel L (J K) ρ (g:H) F q r ∧
          Continuous (fun t => (MZRaw.prim (fun s => q s+J K (r s)) t,
            q t-(g:H)+J K ((ρ:ℂ) • MZRaw.prim (r : ℝ → (Kᗮ : Type _)) t -
              MZRaw.prim ((F:KF) : ℝ → (Kᗮ : Type _)) t))) ∧
          (∀ t≥0,‖q t‖^2+2*ρ*(∫ s in (0:ℝ)..t,‖r s‖^2)≤
              ‖g‖^2+2*(∫ s in (0:ℝ)..t,(inner ℂ (r s) ((F:KF) s)).re)) ∧
          ∀ q' r', FeedbackRel L (J K) ρ (g:H) F q' r' →
            (∀ t≥0,q' t=q t) ∧ r'=r := by
  obtain ⟨V,hV⟩ := MZResidue.unrestricted_original_lift U L hU hgen hc ρ hρ
  have hLd : MZYosida.Dissipative L := by
    intro v
    simpa using MZRawDyson.actual_generator_shift_dissipative L U hU hgen
      (T:=1) (ω:=0) (by norm_num) (fun t ht z=>by simpa using hc t ht.1 z) v
  have hsurj : Function.Surjective (MZYosida.shift L ρ) := by
    intro k
    obtain ⟨v,hv,hLv⟩ := L.mem_graph_iff.mp (hV k)
    refine ⟨v,?_⟩
    rw [MZYosida.shift_apply,hv,hLv]
    change (ρ:ℂ) • V k-((ρ:ℂ) • V k-k)=k
    exact sub_sub_cancel _ _
  have hLc : L.IsClosed := MZYosida.graph_closed_of_range L hLd hρ hsurj
  let A := compressed K V ρ
  have hAg : A.graph=graph K V ρ := compressed_graph K L hLd V ρ hρ hV
  have hd : MZYosida.Dissipative A := by
    intro x
    have h := A.mem_graph x
    rw [hAg] at h
    obtain ⟨v,_,_,he⟩ := graph_energy K L hLd V ρ hV h
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hρ.le (sq_nonneg _))) he
  have hs : Function.Surjective (MZYosida.shift A ρ) := by
    intro k
    let x := transition K V k
    have hg : (x,(ρ:ℂ) • x-k) ∈ A.graph := by rw [hAg,graph_mem]; exact ⟨k,rfl,rfl⟩
    obtain ⟨u,hu,hAu⟩ := A.mem_graph_iff.mp hg
    refine ⟨u,?_⟩
    rw [MZYosida.shift_apply,hu,hAu]
    change (ρ:ℂ) • x-((ρ:ℂ) • x-k)=k
    exact sub_sub_cancel _ _
  let S := MZYosida.limitS A hd hρ hs
  have hS : MZRawDyson.SemigroupOnPositive S :=
    ⟨MZYosida.limitS_cont A hd hρ hs,MZYosida.limitS_zero A hd hρ hs,
      fun t ht s hs' x=> MZYosida.limitS_semigroup A hd hρ hs ht hs' x⟩
  obtain ⟨C,R,hC,hR,hrel⟩ := feedback_forced_operators hgen hU hc hρ
    (fun F : CausalSpace (Kᗮ : Type _) =>
      forced_relation_exists K L U hgen hU hc hLc hLd V ρ hρ hV F F.property)
  refine ⟨S,C,R,hS,(fun t ht x=>MZYosida.limitS_contract A hd hρ hs x ht),hC,hR,
    fun F => (hrel F).1,?_⟩
  intro g
  obtain ⟨q₀,r₀,hinit,heq⟩ := initial_relation_exists K L U hgen hU hc hLc V ρ hρ hV hd hs hAg g
  refine ⟨q₀,r₀,fun t ht=>?_,(hinit.zero_forcing_bounds hgen hU hc hρ).2,hinit,?_⟩
  · rw [heq t,MZYosida.clampedOrbit_agree A hd hρ hs g ht]
  · intro F
    let q := q₀+C F
    let r := r₀+R F
    have hr : FeedbackRel L (J K) ρ (g:H) F q r := by simpa [q,r] using hinit.add (hrel F).1
    have hh := hr.history hgen
    refine ⟨hr,?_,?_,fun q' r' h => h.unique_nonnegative hgen hU hc hρ hr⟩
    · have hri : LocallyIntegrable (fun s => J K (r s)) volume := by
        apply locallyIntegrable_iff.mpr
        intro B hB
        exact (J K).toContinuousLinearMap.integrable_comp
          ((lp_locally_integrable r).integrableOn_isCompact hB)
      apply Continuous.prodMk
      · exact locallyIntegrable_continuous_primitive _
          (q.continuous.locallyIntegrable.add hri)
      · exact (q.continuous.sub continuous_const).add ((J K).continuous.comp
          ((continuous_const.smul (locallyIntegrable_continuous_primitive _ (lp_locally_integrable r))).sub
            (locallyIntegrable_continuous_primitive _ (lp_locally_integrable (F:KF)))))
    · intro t ht
      exact original_feedback_history_energy_H2 U (J K) hc hU.2.1 ρ t hρ ht
        (g:H) q r F hh.1 hh.2.1 hh.2.2.2.2.1 hh.2.2.1 hh.2.2.2.1
        (feedback_lp_square_locally_integrable r)
        (feedback_lp_square_locally_integrable (F:KF)) hh.2.2.2.2.2

end MZFeedbackUnrestricted
