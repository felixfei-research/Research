import MZFeedbackGlobalL2Draft

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem feedback_primitive_congr_ae_positive {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] {r s : ℝ → A}
    (h : r =ᵐ[volume.restrict (Ioi 0)] s) (t : ℝ) (ht : 0≤t) :
    primitive r t=primitive s t := by
  unfold primitive
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  exact integral_congr_ae (h.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)))

theorem OriginalFeedbackHistory.readout_congr
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g : H} {F r s : ℝ → E} {q : ℝ → H} (h : OriginalFeedbackHistory U J ρ g F r q)
    (hs : LocallyIntegrable s volume) (he : r =ᵐ[volume.restrict (Ioi 0)] s) :
    OriginalFeedbackHistory U J ρ g F s q := by
  refine ⟨h.1,h.2.1,hs,h.2.2.2.1,h.2.2.2.2.1,?_⟩
  intro t ht
  rw [← feedback_primitive_congr_ae_positive he t ht]
  have he' : (fun x => q x+J (r x)) =ᵐ[volume.restrict (Ioi 0)] (fun x=>q x+J (s x)) := by
    filter_upwards [he] with x hx
    simp [hx]
  rw [← feedback_primitive_congr_ae_positive he' t ht]
  exact h.2.2.2.2.2 t ht

theorem feedback_causal_L2_ext {p q : L2} (hp : Causal p) (hq : Causal q)
    (he : (p : ℝ → E) =ᵐ[volume.restrict (Ioi 0)] q) : p=q := by
  apply Lp.ext
  have hz : ∀ᵐ t : ℝ ∂volume, t≠0 := by rw [ae_iff]; simp
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp he,hp,hq,hz] with t he' h₁ h₂ hn
  rcases (lt_or_gt_of_ne hn) with ht | ht
  · rw [h₁ ht,h₂ ht]
  · exact he' ht

theorem feedback_causal_L2_sub {p q : L2} (hp : Causal p) (hq : Causal q) : Causal (p-q) := by
  filter_upwards [Lp.coeFn_sub p q,hp,hq] with t he h₁ h₂ ht
  rw [he,Pi.sub_apply,h₁ ht,h₂ ht,sub_self]

theorem feedback_unweight_zero {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] (f : ℝ → A) :
    unweight 0 f = f := by funext s; simp [unweight]

theorem feedback_lp_locally_integrable (p : L2) : LocallyIntegrable (p : ℝ → E) volume := by
  simpa only [feedback_unweight_zero] using unweight_lp_locally_integrable 0 p

theorem feedback_lp_square_locally_integrable (p : L2) :
    LocallyIntegrable (fun s => ‖p s‖^2) volume :=
  ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p)).mp (Lp.memLp p)).locallyIntegrable

theorem feedback_prime_CLM_zero (t : ℝ) (ht : 0≤t) (p : L2) :
    weightedPrimitiveCLM 0 t (by norm_num) p=primitive (p : ℝ → E) t := by
  rw [weightedPrimitiveCLM_exact 0 t (by norm_num) ht]
  have he : unweight 0 (p : ℝ → E) = p := by funext s; simp [unweight]
  rw [he]

theorem feedback_BCF_primitive_tendsto (t : ℝ) (ht : 0≤t) (q : ℕ → ℝ →ᵇ H) (v : ℝ →ᵇ H)
    (hv : Tendsto q atTop (𝓝 v)) :
    Tendsto (fun n => primitive (q n) t) atTop (𝓝 (primitive v t)) := by
  simpa only [feedback_unweight_zero] using tendsto_q_primitive 0 t ht q v hv

#print axioms OriginalFeedbackHistory.readout_congr
end MZResidue
