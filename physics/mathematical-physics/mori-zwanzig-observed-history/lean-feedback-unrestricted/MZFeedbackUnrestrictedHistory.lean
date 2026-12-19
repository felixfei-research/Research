import MZUnrestrictedEnergyH2

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
local notation "primitive" => MZRaw.prim
namespace MZFeedbackUnrestricted
open MZResidue
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def OriginalFeedbackHistory (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H) (ρ : ℝ)
    (g : H) (F r : ℝ → E) (q : ℝ → H) : Prop :=
  Continuous q ∧ q 0=g ∧ LocallyIntegrable r volume ∧ LocallyIntegrable F volume ∧
  (∀ t,J.toContinuousLinearMap.adjoint (q t)=0) ∧
  (∀ t≥0, InGeneratorGraph U (primitive (fun s=>q s+J (r s)) t)
    (q t-g+J ((ρ:ℂ) • primitive r t-primitive F t)))

set_option maxHeartbeats 1000000 in
theorem OriginalFeedbackHistory.sub
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g₀ g₁ : H} {F₀ F₁ r₀ r₁ : ℝ → E} {q₀ q₁ : ℝ → H}
    (h₀ : OriginalFeedbackHistory U J ρ g₀ F₀ r₀ q₀)
    (h₁ : OriginalFeedbackHistory U J ρ g₁ F₁ r₁ q₁) :
    OriginalFeedbackHistory U J ρ (g₀-g₁) (F₀-F₁) (r₀-r₁) (q₀-q₁) := by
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

theorem OriginalFeedbackHistory.neg
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g : H} {F r : ℝ → E} {q : ℝ → H} (h : OriginalFeedbackHistory U J ρ g F r q) :
    OriginalFeedbackHistory U J ρ (-g) (-F) (-r) (-q) := by
  have hz : OriginalFeedbackHistory U J ρ 0 0 0 0 := by
    refine ⟨continuous_const,rfl,locallyIntegrable_zero,locallyIntegrable_zero,by simp,?_⟩
    intro t ht
    simp [MZRaw.prim,InGeneratorGraph,hasDerivWithinAt_const]
  simpa only [zero_sub] using hz.sub h

theorem OriginalFeedbackHistory.add
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g₀ g₁ : H} {F₀ F₁ r₀ r₁ : ℝ → E} {q₀ q₁ : ℝ → H}
    (h₀ : OriginalFeedbackHistory U J ρ g₀ F₀ r₀ q₀)
    (h₁ : OriginalFeedbackHistory U J ρ g₁ F₁ r₁ q₁) :
    OriginalFeedbackHistory U J ρ (g₀+g₁) (F₀+F₁) (r₀+r₁) (q₀+q₁) := by
  simpa only [sub_neg_eq_add] using h₀.sub h₁.neg

theorem OriginalFeedbackHistory.force_primitive_congr
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g : H} {F G r : ℝ → E} {q : ℝ → H} (h : OriginalFeedbackHistory U J ρ g F r q)
    (hG : LocallyIntegrable G volume)
    (he : ∀ t≥0, primitive F t=primitive G t) : OriginalFeedbackHistory U J ρ g G r q := by
  refine ⟨h.1,h.2.1,h.2.2.1,hG,h.2.2.2.2.1,?_⟩
  intro t ht
  rw [← he t ht]
  exact h.2.2.2.2.2 t ht

#print axioms OriginalFeedbackHistory.sub
end MZFeedbackUnrestricted
