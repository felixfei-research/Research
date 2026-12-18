import MZFeedbackArbitraryInitialDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

omit [DecidableEq I] in
theorem feedbackWeight_Lp (f : L2) : MemLp (weightedHalf 1 f) 2 volume := by
  have hm : AEStronglyMeasurable (weightedHalf 1 f) volume :=
    ((((continuous_const.mul continuous_id).rexp.aestronglyMeasurable.smul
       (Lp.aestronglyMeasurable f))).indicator measurableSet_Ioi)
  apply (Lp.memLp f).mono hm
  filter_upwards [] with s
  by_cases hs : s∈Ioi (0:ℝ)
  · rw [weightedHalf,indicator_of_mem hs,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-(1:ℝ)*s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hs])
    exact mul_le_of_le_one_left (norm_nonneg _) he
  · simp [weightedHalf,indicator_of_notMem hs]

theorem original_feedback_zero_initial_forced_unweight
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ) (f : L2) :
    ∃ (q : ℝ → H) (r : ℝ → E),
      OriginalFeedbackHistory U J ρ 0 f r q ∧ LocallyIntegrable (fun s=>‖r s‖^2) volume := by
  let fp := (feedbackWeight_Lp f).toLp (weightedHalf 1 f)
  let p := filteredLineMap U J hU hc hu h0 1 ρ (by norm_num) hρ fp
  have hp : Causal fp := weightedHalf_toLp_causal _ _ (feedbackWeight_Lp f)
  obtain ⟨q,hq,hq0,hqP,hqG⟩ :=
    actual_causal_graph_history_all_weighted U J hU hc hu h0 1 ρ (by norm_num) hρ fp hp
  have hsince : OriginalFeedbackHistory U J ρ 0 (unweight 1 fp) (unweight 1 p) q := by
    refine ⟨hq,hq0 _ le_rfl,unweight_lp_locally_integrable _ p,unweight_lp_locally_integrable _ fp,hqP,?_⟩
    simpa only [sub_zero] using hqG
  have hsame (t : ℝ) (ht : 0≤t) : primitive (unweight 1 fp) t=primitive f t := by
    rw [← weightedPrimitiveCLM_exact 1 t (by norm_num) ht]
    exact weightedPrimitive_of_weightedHalf 1 t (by norm_num) ht f (feedbackWeight_Lp f)
  exact ⟨q,unweight 1 p,hsince.force_primitive_congr (feedback_lp_locally_integrable f) hsame,
    unweight_lp_square_locally_integrable _ p⟩

#print axioms original_feedback_zero_initial_forced_unweight
end MZResidue
