import MZFeedbackHistoryLinearDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

omit [DecidableEq I] in
theorem unweight_lp_square_locally_integrable (a : ℝ) (p : L2) :
    LocallyIntegrable (fun s => ‖unweight a p s‖^2) volume := by
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p)).mp (Lp.memLp p)
  apply locallyIntegrable_iff.mpr
  intro K hK
  let b (s : ℝ) := Real.exp (a*s)^2
  have hb : Continuous b := ((continuous_const.mul continuous_id).rexp).pow 2
  obtain ⟨C,hC⟩ := (hK.image hb).bddAbove
  have hm : IntegrableOn (fun s => b s*‖p s‖^2) K volume := by
    let bb := K.indicator b
    have hbb : AEStronglyMeasurable bb (volume.restrict K) :=
      (hb.stronglyMeasurable.indicator hK.measurableSet).aestronglyMeasurable
    have he := (hsq.integrableOn (s:=K)).bdd_mul hbb ⟨max C 0,fun s => by
      by_cases hs : s∈K
      · rw [show bb s=b s from indicator_of_mem hs _,
          Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact (hC ⟨s,hs,rfl⟩).trans (le_max_left _ _)
      · simp only [bb,indicator_of_notMem hs,norm_zero]
        exact le_max_right _ _⟩
    refine he.congr ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with s hs
    simp [bb,hs]
  refine hm.congr (Filter.Eventually.of_forall fun s => ?_)
  simp [unweight,b,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem weightedHalf_toLp_causal (a : ℝ) (f : ℝ → E)
    (hf : MemLp (weightedHalf a f) 2 volume) :
    Causal (hf.toLp (weightedHalf a f)) := by
  filter_upwards [hf.coeFn_toLp] with t ht hn
  rw [ht,weightedHalf,indicator_of_notMem (show t∉Ioi (0:ℝ) from not_lt.mpr hn.le)]

set_option maxHeartbeats 1000000 in
theorem original_feedback_dense_domain_zero_input
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ)
    {v w : H} (hvw : InGeneratorGraph U v w) :
    ∃ (q : ℝ → H) (r : ℝ → E), OriginalFeedbackHistory U J ρ (feedbackOrthogonalProjection J v) 0 r q ∧
      LocallyIntegrable (fun s => ‖r s‖^2) volume := by
  let P := J.toContinuousLinearMap.adjoint
  let u := fun s => feedbackOrthogonalProjection J (feedbackOrbit U v s)
  let r := fun s => P (feedbackOrbit U v s)
  let F := fun s => (ρ:ℂ) • r s-P (feedbackOrbit U w s)
  obtain ⟨huC,hrC,hFC,hu0,huP,huG⟩ :=
    actual_ambient_feedback_domain_history U J hU hc hu h0 ρ hvw
  have hA : OriginalFeedbackHistory U J ρ (feedbackOrthogonalProjection J v) F r u :=
    ⟨huC,hu0,hrC.locallyIntegrable,hFC.locallyIntegrable,huP,huG⟩
  let B := ‖(ρ:ℂ)‖*(‖P‖*‖v‖)+‖P‖*‖w‖
  have hbound (s : ℝ) : ‖F s‖ ≤ B * Real.exp (0*s) := by
    simp only [zero_mul,Real.exp_zero,mul_one]
    have h₁ : ‖P (feedbackOrbit U v s)‖≤‖P‖*‖v‖ :=
      (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc (max s 0) (le_max_right s 0) v) (norm_nonneg _))
    have h₂ : ‖P (feedbackOrbit U w s)‖≤‖P‖*‖w‖ :=
      (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc (max s 0) (le_max_right s 0) w) (norm_nonneg _))
    apply (norm_sub_le _ _).trans
    rw [norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)) h₂
  have hm := (weightedHalf_integrable 1 0 B (by norm_num) F hFC hbound).2
  let fp := hm.toLp (weightedHalf 1 F)
  have hp : Causal fp := weightedHalf_toLp_causal _ _ hm
  let p := filteredLineMap U J hU hc hu h0 1 ρ (by norm_num) hρ fp
  obtain ⟨z,hz,hz0,hzP,hzG⟩ :=
    actual_causal_graph_history_all_weighted U J hU hc hu h0 1 ρ (by norm_num) hρ fp hp
  have hzH : OriginalFeedbackHistory U J ρ 0 (unweight 1 fp) (unweight 1 p) z := by
    refine ⟨hz,hz0 0 le_rfl,unweight_lp_locally_integrable _ p,unweight_lp_locally_integrable _ fp,hzP,?_⟩
    simpa only [sub_zero] using hzG
  have hsame (t : ℝ) (ht : 0≤t) : primitive (unweight 1 fp) t=primitive F t := by
    rw [← weightedPrimitiveCLM_exact 1 t (by norm_num) ht]
    exact weightedPrimitive_of_weightedHalf 1 t (by norm_num) ht F hm
  have hzF : OriginalFeedbackHistory U J ρ 0 F (unweight 1 p) z :=
    hzH.force_primitive_congr hFC.locallyIntegrable hsame
  refine ⟨u-z,r-unweight 1 p,?_,?_⟩
  · simpa only [sub_zero,sub_self] using hA.sub hzF
  · simpa using feedback_sq_local r (unweight 1 p) hrC.locallyIntegrable
      (unweight_lp_locally_integrable _ p) (hrC.norm.pow 2).locallyIntegrable
      (unweight_lp_square_locally_integrable _ p) 1

#print axioms original_feedback_dense_domain_zero_input
end MZResidue
