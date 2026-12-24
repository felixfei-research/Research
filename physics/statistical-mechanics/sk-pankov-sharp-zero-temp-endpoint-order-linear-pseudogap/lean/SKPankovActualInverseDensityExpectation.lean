import SKPankovActualInverseJacobianUniform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A uniform pathwise limit of inverse density weights on a spatial set,
with one integrable random envelope, yields uniform convergence of their
expectations. A moving-point argument avoids assuming measurability of
an uncountable supremum. -/

open Set Filter MeasureTheory
open scoped Topology

namespace SKPankov
noncomputable section

theorem actual_inverse_density_uniform_expectation
    {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (K : Set α)
    (F : ℕ → Ω → α → ℝ) (F₁ : Ω → α → ℝ) (B : Ω → ℝ)
    (hM : ∀ n x, x∈K → AEStronglyMeasurable (fun ω => F n ω x) P)
    (hB : Integrable B P)
    (hDom : ∀ᵐ ω ∂P, ∀ n x, x∈K → |F n ω x|≤B ω)
    (hU : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => F n ω) (F₁ ω) atTop K) :
    TendstoUniformlyOn (fun n x => ∫ ω, F n ω x ∂P)
      (fun x => ∫ ω, F₁ ω x ∂P) atTop K := by
  let E (n : ℕ) (x : α) := ∫ ω, F n ω x ∂P
  let E₁ (x : α) := ∫ ω, F₁ ω x ∂P
  have hDom₁ : ∀ᵐ ω ∂P, ∀ x∈K, |F₁ ω x|≤B ω := by
    filter_upwards [hDom,hU] with ω hD hUω
    intro x hx
    have hl := hUω.tendsto_at hx
    exact (le_of_tendsto ((continuous_abs.tendsto _).comp hl)
      (Filter.Eventually.of_forall fun n => hD n x hx))
  have hF₁M (x : α) (hx : x∈K) : AEStronglyMeasurable (fun ω => F₁ ω x) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n=>hM n x hx)
      (hU.mono fun _ h => h.tendsto_at hx)
  have hI (n : ℕ) (x : α) (hx : x∈K) : Integrable (fun ω => F n ω x) P :=
    hB.mono' (hM n x hx) (hDom.mono fun ω h => by simpa only [Real.norm_eq_abs] using h n x hx)
  have hI₁ (x : α) (hx : x∈K) : Integrable (fun ω => F₁ ω x) P :=
    hB.mono' (hF₁M x hx) (hDom₁.mono fun ω h => by simpa only [Real.norm_eq_abs] using h x hx)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_cases hK : K.Nonempty
  · classical
    have hChoose (n : ℕ) : ∃ x∈K,
        (¬ ∀ x∈K, dist (E₁ x) (E n x)<ε) → ε≤dist (E₁ x) (E n x) := by
      by_cases h : ∀ x∈K, dist (E₁ x) (E n x)<ε
      · obtain ⟨x,hx⟩ := hK
        exact ⟨x,hx,fun hh => (hh h).elim⟩
      · push_neg at h
        obtain ⟨x,hx,hb⟩ := h
        exact ⟨x,hx,fun _ => hb⟩
    choose a ha hBad using hChoose
    let G (n : ℕ) (ω : Ω) := |F n ω (a n)-F₁ ω (a n)|
    have hGM (n : ℕ) : AEStronglyMeasurable (G n) P :=
      by simpa only [G,Real.norm_eq_abs,Pi.sub_apply] using
        ((hM n (a n) (ha n)).sub (hF₁M (a n) (ha n))).norm
    have hGD (n : ℕ) : ∀ᵐ ω ∂P, ‖G n ω‖≤2*B ω := by
      filter_upwards [hDom,hDom₁] with ω hD hD₁
      have h := abs_sub (F n ω (a n)) (F₁ ω (a n))
      rw [Real.norm_eq_abs]
      dsimp only [G]
      rw [abs_abs]
      linarith only [h,hD n (a n) (ha n),hD₁ (a n) (ha n)]
    have hGL : ∀ᵐ ω ∂P, Tendsto (fun n=>G n ω) atTop (𝓝 0) := by
      filter_upwards [hU] with ω hUω
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUω δ hδ] with n hn
      have h := hn (a n) (ha n)
      rw [Real.dist_eq,abs_sub_comm] at h
      simpa only [Real.dist_eq,sub_zero,G,abs_abs] using h
    have hConv := tendsto_integral_of_dominated_convergence (μ:=P) (F:=G) (f:=fun _ => (0:ℝ))
      (fun ω=>2*B ω) hGM (hB.const_mul 2) hGD hGL
    have hConv₀ : Tendsto (fun n=>∫ ω,G n ω ∂P) atTop (𝓝 0) := by
      simpa only [integral_zero] using hConv
    filter_upwards [hConv₀.eventually (Iio_mem_nhds hε)] with n hn
    by_contra hnot
    have hbad := hBad n hnot
    have hIneq : dist (E₁ (a n)) (E n (a n)) ≤ ∫ ω, G n ω ∂P := by
      rw [Real.dist_eq,abs_sub_comm]
      dsimp only [E,E₁,G]
      rw [← integral_sub (hI n _ (ha n)) (hI₁ _ (ha n))]
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ:=P) (f:=fun ω => F n ω (a n)-F₁ ω (a n))
    linarith only [hbad,hIneq,hn]
  · exact Filter.Eventually.of_forall fun n x hx => (hK ⟨x,hx⟩).elim

/-- Choose the pathwise limiting weight itself; its measurability at each
spatial point follows from the actual a.s. limit and need not be supplied. -/
theorem actual_inverse_density_expectation_limit_exists
    {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (K : Set α)
    (F : ℕ → Ω → α → ℝ) (B : Ω → ℝ)
    (hM : ∀ n x, x∈K → AEStronglyMeasurable (fun ω => F n ω x) P)
    (hB : Integrable B P)
    (hDom : ∀ᵐ ω ∂P, ∀ n x, x∈K → |F n ω x|≤B ω)
    (hPath : ∀ᵐ ω ∂P, ∃ f : α → ℝ,
      TendstoUniformlyOn (fun n => F n ω) f atTop K) :
    ∃ p₁ : α → ℝ, TendstoUniformlyOn (fun n x => ∫ ω,F n ω x ∂P) p₁ atTop K := by
  classical
  let F₁ (ω : Ω) := if h : ∃ f : α → ℝ, TendstoUniformlyOn (fun n => F n ω) f atTop K
    then Classical.choose h else fun _ => 0
  have hU : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => F n ω) (F₁ ω) atTop K := by
    filter_upwards [hPath] with ω h
    simp only [F₁,dif_pos h]
    exact Classical.choose_spec h
  exact ⟨fun x=>∫ ω,F₁ ω x ∂P,actual_inverse_density_uniform_expectation P K F F₁ B hM hB hDom hU⟩

#print axioms actual_inverse_density_uniform_expectation
#print axioms actual_inverse_density_expectation_limit_exists

end
end SKPankov
