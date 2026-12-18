import MZObservedFiniteUniquenessDraft
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

def OriginalFeedbackHistoryOn (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H) (ρ T : ℝ)
    (g : H) (F r : ℝ → E) (q : ℝ → H) : Prop :=
  Continuous q ∧ q 0=g ∧ LocallyIntegrable r volume ∧ LocallyIntegrable F volume ∧
  (∀ t,J.toContinuousLinearMap.adjoint (q t)=0) ∧
  (∀ t∈Icc 0 T, InGeneratorGraph U (primitive (fun s=>q s+J (r s)) t)
    (q t-g+J ((ρ:ℂ) • primitive r t-primitive F t)))

set_option maxHeartbeats 1000000 in
theorem OriginalFeedbackHistoryOn.sub
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ T : ℝ}
    {g₀ g₁ : H} {F₀ F₁ r₀ r₁ : ℝ → E} {q₀ q₁ : ℝ → H}
    (h₀ : OriginalFeedbackHistoryOn U J ρ T g₀ F₀ r₀ q₀)
    (h₁ : OriginalFeedbackHistoryOn U J ρ T g₁ F₁ r₁ q₁) :
    OriginalFeedbackHistoryOn U J ρ T (g₀-g₁) (F₀-F₁) (r₀-r₁) (q₀-q₁) := by
  obtain ⟨hq₀,hq0,hr₀,hf₀,ho₀,hg₀⟩ := h₀
  obtain ⟨hq₁,hq1,hr₁,hf₁,ho₁,hg₁⟩ := h₁
  refine ⟨hq₀.sub hq₁,by simp [hq0,hq1],hr₀.sub hr₁,hf₀.sub hf₁,
    (fun t => by simp [map_sub,ho₀,ho₁]),?_⟩
  intro t ht
  have h := (hg₀ t ht).sub (hg₁ t ht)
  unfold InGeneratorGraph at h ⊢
  have hfun : (fun s => (q₀-q₁) s+J ((r₀-r₁) s)) =
      (fun s => (q₀ s+J (r₀ s))-(q₁ s+J (r₁ s))) := by
    funext s
    simp only [Pi.sub_apply]
    change q₀ s-q₁ s + J.toContinuousLinearMap (r₀ s-r₁ s) =
      (q₀ s+J.toContinuousLinearMap (r₀ s))-(q₁ s+J.toContinuousLinearMap (r₁ s))
    rw [map_sub]
    abel
  let j := J.toContinuousLinearMap
  have hi (r : ℝ → E) (q : ℝ → H) (hr : LocallyIntegrable r volume) (hq : Continuous q) :
      IntervalIntegrable (fun s=>q s+j (r s)) volume 0 t :=
    (hq.intervalIntegrable 0 t).add (intervalIntegrable_iff.mpr
      (j.integrable_comp (intervalIntegrable_iff.mp (locInt_interval _ hr 0 t))))
  have hX : primitive (fun s=>q₀ s+J (r₀ s)-(q₁ s+J (r₁ s))) t =
      primitive (fun s=>q₀ s+J (r₀ s)) t-primitive (fun s=>q₁ s+J (r₁ s)) t :=
    intervalIntegral.integral_sub (hi r₀ q₀ hr₀ hq₀) (hi r₁ q₁ hr₁ hq₁)
  have hR : primitive (r₀-r₁) t=primitive r₀ t-primitive r₁ t :=
    intervalIntegral.integral_sub (locInt_interval _ hr₀ 0 t) (locInt_interval _ hr₁ 0 t)
  have hF : primitive (F₀-F₁) t=primitive F₀ t-primitive F₁ t :=
    intervalIntegral.integral_sub (locInt_interval _ hf₀ 0 t) (locInt_interval _ hf₁ 0 t)
  rw [hfun,hX,hR,hF]
  convert h using 1
  · ext s
    simp only [map_sub,Pi.sub_apply]
  · simp only [Pi.sub_apply,smul_sub]
    change q₀ t-q₁ t-(g₀-g₁)+j
        ((ρ:ℂ) • primitive r₀ t-(ρ:ℂ) • primitive r₁ t-(primitive F₀ t-primitive F₁ t)) =
      (q₀ t-g₀+j ((ρ:ℂ) • primitive r₀ t-primitive F₀ t))-
        (q₁ t-g₁+j ((ρ:ℂ) • primitive r₁ t-primitive F₁ t))
    simp only [map_sub]
    abel

theorem OriginalFeedbackHistoryOn.unique
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ T : ℝ} (hρ : 0<ρ) (hT : 0<T)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v)
    {g : H} {F r₀ r₁ : ℝ → E} {q₀ q₁ : ℝ → H}
    (h₀ : OriginalFeedbackHistoryOn U J ρ T g F r₀ q₀)
    (h₁ : OriginalFeedbackHistoryOn U J ρ T g F r₁ q₁) :
    (∀ t∈Icc 0 T,q₀ t=q₁ t) ∧ (r₀=ᵐ[volume.restrict (Ioc 0 T)] r₁) := by
  have h : OriginalFeedbackHistoryOn U J ρ T 0 0 (r₀-r₁) (q₀-q₁) := by simpa using h₀.sub h₁
  obtain ⟨hq,hq0,hr,_,ho,hG⟩ := h
  have he := finite_zero_integrated_graph_history_vanishes U J hc h0 ρ T hρ hT (q₀-q₁) (r₀-r₁) hq hq0
    (fun t ht => (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (locInt_interval _ hr 0 t)) ho
    (fun t ht => by simpa [show primitive (0 : ℝ → E) t=0 by simp [primitive]] using hG t ht)
  refine ⟨fun t ht=>sub_eq_zero.mp (he t ht).1,?_⟩
  filter_upwards [feedback_primitive_zero_ae_finite (r₀-r₁) hr T hT (fun t ht=>(he t ht).2)]
    with t he
  exact sub_eq_zero.mp he

theorem OriginalFeedbackHistory.on_horizon
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g : H} {F r : ℝ → E} {q : ℝ → H}
    (h : OriginalFeedbackHistory U J ρ g F r q) (T : ℝ) :
    OriginalFeedbackHistoryOn U J ρ T g F r q :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,fun t ht=>h.2.2.2.2.2 t ht.1⟩

#print axioms OriginalFeedbackHistoryOn.unique
end MZResidue
