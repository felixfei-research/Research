import MakTrueMarkedFiber
open MeasureTheory Filter Finset Set
open scoped Topology
namespace MakWindow
variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [DecidableEq I]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Exact test of the two coordinates of a window observation: all edge
labels and the entire binary marking, multiplied by the matching shape
event. Neither the labels nor the marks are replaced by a finite set of
test frequencies. -/
theorem labelled_fiber_test
    (g : ℕ→Ω→I→Bool) (g₀ : Ω→I→Bool)
    (hMark : ∀ n i, Measurable (fun ω => g n ω i))
    (hMark₀ : ∀ i,Measurable (fun ω => g₀ ω i))
    (Z : ℕ→Set Ω) (Z₀ : Set Ω)
    (x : ℕ→Ω→I→ℝ) (x₀ : Ω→I→ℝ)
    (env : ℕ→{m : MeasurableSpace Ω // m≤mΩ}) (env₀ : {m : MeasurableSpace Ω // m≤mΩ})
    (hZ : ∀ n,@MeasurableSet Ω (env n).val (Z n)) (hZ₀ : @MeasurableSet Ω env₀.val Z₀)
    (hx : ∀ n,@Measurable Ω (I→ℝ) (env n).val _ (x n))
    (hx₀ : @Measurable Ω (I→ℝ) env₀.val _ x₀)
    (hShape : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,(ω∈Z n ↔ ω∈Z₀))
    (hLabel : ∀ᵐ ω ∂μ, ω∈Z₀ → Tendsto (fun n => x n ω) atTop (𝓝 (x₀ ω)))
    (Φ : (I→ℝ)→(I→Bool)→ℝ) (hΦ : ∀ σ,Continuous (fun x => Φ x σ))
    (C : ℝ) (hC : 0≤C) (hB : ∀ z σ,|Φ z σ|≤C)
    (hPattern : ∀ (f : ℕ→Ω→ℝ) (f₀ : Ω→ℝ),
      (∀ n,@Measurable Ω ℝ (env n).val _ (f n)) → @Measurable Ω ℝ env₀.val _ f₀ →
      (∀ n ω,|f n ω|≤C) → (∀ ω,|f₀ ω|≤C) →
      (∀ᵐ ω ∂μ,Tendsto (fun n => f n ω) atTop (𝓝 (f₀ ω))) →
      ∀ A D : Finset I,
      Tendsto (fun n => ∫ ω,f n ω*oneIf (includes (g n) A ω ∧ absent (g n) D ω) ∂μ) atTop
        (𝓝 (∫ ω,f₀ ω*oneIf (includes g₀ A ω ∧ absent g₀ D ω) ∂μ))) :
    Tendsto (fun n => ∫ ω,(Z n).indicator (fun ω => Φ (x n ω) (g n ω)) ω ∂μ)
      atTop (𝓝 (∫ ω,Z₀.indicator (fun ω => Φ (x₀ ω) (g₀ ω)) ω ∂μ)) := by
  classical
  let F n σ := (Z n).indicator (fun ω => Φ (x n ω) σ)
  let F₀ σ := Z₀.indicator (fun ω => Φ (x₀ ω) σ)
  have hF (n σ) : @Measurable Ω ℝ (env n).val _ (F n σ) :=
    ((hΦ σ).measurable.comp (hx n)).indicator (hZ n)
  have hF₀ (σ) : @Measurable Ω ℝ env₀.val _ (F₀ σ) :=
    ((hΦ σ).measurable.comp hx₀).indicator hZ₀
  have hB' (n σ ω) : |F n σ ω|≤C := by
    by_cases h : ω∈Z n <;> simpa [F,Set.indicator,h,hC] using (hB (x n ω) σ)
  have hB₀' (σ ω) : |F₀ σ ω|≤C := by
    by_cases h : ω∈Z₀ <;> simpa [F₀,Set.indicator,h,hC] using (hB (x₀ ω) σ)
  have hT (σ) : ∀ᵐ ω ∂μ,Tendsto (fun n => F n σ ω) atTop (𝓝 (F₀ σ ω)) := by
    filter_upwards [hShape,hLabel] with ω hS hL
    by_cases hz : ω∈Z₀
    · rw [show F₀ σ ω=Φ (x₀ ω) σ from indicator_of_mem hz _]
      apply ((hΦ σ).continuousAt.tendsto.comp (hL hz)).congr'
      exact hS.mono fun n h => (indicator_of_mem (h.mpr hz) (fun ω => Φ (x n ω) σ)).symm
    · rw [show F₀ σ ω=0 from indicator_of_notMem hz _]
      refine tendsto_const_nhds.congr' ?_
      exact hS.mono fun n h => (indicator_of_notMem (hz ∘ h.mp) _).symm
  have integ (g' : Ω→I→Bool) (hm : ∀ i,Measurable (fun ω => g' ω i))
      (f : Ω→ℝ) (hf : Measurable f) (hfb : ∀ ω,|f ω|≤C) (σ : I→Bool) :
      Integrable (fun ω => f ω*oneIf (includes g' (ones σ) ω ∧ absent g' (zeros σ) ω)) μ := by
    have hEq : (fun ω => f ω*oneIf (includes g' (ones σ) ω ∧ absent g' (zeros σ) ω)) =
        ({ω | includes g' (ones σ) ω ∧ absent g' (zeros σ) ω} : Set Ω).indicator f := by
      funext ω
      by_cases h : includes g' (ones σ) ω ∧ absent g' (zeros σ) ω <;> simp [oneIf,Set.indicator,h]
    rw [hEq]
    exact ((integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hfb ω)).indicator
      ((measurable_includes g' hm _).inter (measurable_absent g' hm _))
  have hT' := joint_all_marked_tests g g₀ F F₀
    (fun n σ => integ (g n) (hMark n) _ ((hF n σ).mono (env n).property le_rfl) (hB' n σ) σ)
    (fun σ => integ g₀ hMark₀ _ ((hF₀ σ).mono env₀.property le_rfl) (hB₀' σ) σ)
    (fun σ => hPattern (fun n => F n σ) (F₀ σ) (fun n => hF n σ) (hF₀ σ)
      (fun n => hB' n σ) (hB₀' σ) (hT σ) (ones σ) (zeros σ))
  simpa [F,F₀,Set.indicator] using hT'

end MakWindow
