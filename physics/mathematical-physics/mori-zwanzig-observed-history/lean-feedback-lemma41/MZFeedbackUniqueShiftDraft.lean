import MZFeedbackForcedBoundsDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem OriginalFeedbackHistory.unique [DecidableEq I]
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ} (hρ : 0<ρ)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v)
    {g : H} {F r₀ r₁ : ℝ → E} {q₀ q₁ : ℝ → H}
    (h₀ : OriginalFeedbackHistory U J ρ g F r₀ q₀)
    (h₁ : OriginalFeedbackHistory U J ρ g F r₁ q₁) :
    (∀ t≥0,q₀ t=q₁ t) ∧ (r₀=ᵐ[volume.restrict (Ioi 0)] r₁) := by
  have h : OriginalFeedbackHistory U J ρ 0 0 (r₀-r₁) (q₀-q₁) := by simpa using h₀.sub h₁
  obtain ⟨hq,hq0,hr,_,ho,hG⟩ := h
  have he := zero_integrated_graph_history_vanishes U J hc h0 ρ hρ (q₀-q₁) (r₀-r₁) hq hq0
    (fun t ht => (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (locInt_interval _ hr 0 t)) ho
    (fun t ht => by simpa [show primitive (0 : ℝ → E) t=0 by simp [primitive]] using hG t ht)
  refine ⟨fun t ht=>sub_eq_zero.mp (he t ht).1,?_⟩
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [zero_primitive_implies_ae_zero_positive (r₀-r₁) hr (fun t ht=>(he t ht).2)] with t he ht
  exact sub_eq_zero.mp (he ht)

theorem feedback_locallyIntegrable_shift {A : Type*} [NormedAddCommGroup A]
    (f : ℝ → A) (hf : LocallyIntegrable f volume) (s : ℝ) :
    LocallyIntegrable (fun t => f (t+s)) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  let e := Homeomorph.addRight s
  exact ((measurePreserving_add_right volume s).integrableOn_image e.measurableEmbedding).mp
    (hf.integrableOn_isCompact (hK.image e.continuous))

theorem feedback_primitive_shift {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] (f : ℝ → A) (hf : LocallyIntegrable f volume) (s t : ℝ) :
    primitive (fun u => f (u+s)) t=primitive f (s+t)-primitive f s := by
  unfold primitive
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm t s,
    intervalIntegral.integral_interval_sub_left (locInt_interval _ hf _ _) (locInt_interval _ hf _ _)]

omit [DecidableEq I] in
set_option maxHeartbeats 1000000 in
theorem OriginalFeedbackHistory.shift_zero
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g : H} {r : ℝ → E} {q : ℝ → H}
    (h : OriginalFeedbackHistory U J ρ g 0 r q) (s : ℝ) (hs : 0≤s) :
    OriginalFeedbackHistory U J ρ (q s) 0 (fun t=>r (t+s)) (fun t=>q (t+s)) := by
  obtain ⟨hq,hq0,hr,hf,ho,hG⟩ := h
  refine ⟨hq.comp (continuous_id.add continuous_const),by simp,
    feedback_locallyIntegrable_shift _ hr _,locallyIntegrable_zero,fun t=>ho _,?_⟩
  intro t ht
  let j := J.toContinuousLinearMap
  have hi : LocallyIntegrable (fun s => q s+j (r s)) volume :=
    hq.locallyIntegrable.add (locallyIntegrable_iff.mpr
       (fun K hK => j.integrable_comp (hr.integrableOn_isCompact hK)))
  have e := generatorGraph_sub_smul U (hG (s+t) (by linarith)) (hG s hs) 1
  rw [one_smul,one_smul] at e
  change InGeneratorGraph U (primitive (fun u => q (u+s)+j (r (u+s))) t)
    (q (t+s)-q s+j ((ρ:ℂ) • primitive (fun u=>r (u+s)) t-primitive 0 t))
  rw [feedback_primitive_shift _ hi,feedback_primitive_shift _ hr]
  have hz (t : ℝ) : primitive (0:ℝ → E) t=0 := by simp [primitive]
  simp only [hz,sub_zero] at e ⊢
  rw [add_comm t s]
  convert e using 1
  change q (s+t)-q s+j ((ρ:ℂ) • (primitive r (s+t)-primitive r s)) =
    (q (s+t)-g+j ((ρ:ℂ) • primitive r (s+t)))-(q s-g+j ((ρ:ℂ) • primitive r s))
  rw [smul_sub,map_sub]
  abel

#print axioms OriginalFeedbackHistory.unique
#print axioms OriginalFeedbackHistory.shift_zero
end MZResidue
