import MakSampledInduced
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

theorem integral_difference_on_bad_set (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g : Ω→ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (C : ℝ) (hC : 0≤C) (hbf : ∀ ω,|f ω|≤C) (hbg : ∀ ω,|g ω|≤C)
    (A : Set Ω) (hA : MeasurableSet A) (he : ∀ ω∉A,f ω=g ω) :
    |(∫ ω,f ω ∂μ)-(∫ ω,g ω ∂μ)|≤(2*C)*μ.real A := by
  rw [←integral_sub hf hg,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hh (ω : Ω) : ‖f ω-g ω‖ ≤ A.indicator (fun _ => 2*C) ω := by
    rw [Real.norm_eq_abs]
    by_cases h : ω∈A
    · rw [indicator_of_mem h]
      exact (abs_sub _ _).trans (by linarith [hbf ω,hbg ω])
    · simp [he ω h,h]
  have hb := integral_mono (hf.sub hg).norm ((integrable_const (2*C)).indicator hA) hh
  exact hb.trans_eq (by rw [integral_indicator_const _ hA,smul_eq_mul,mul_comm])

/-- Combine exact agreement of the physical sampled observations off a
rare bad event with the corresponding bounded continuous window tests. -/
theorem remove_sampled_ball_cost_cutoff (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : ℕ→Ω→ℝ) (Z₀ : Ω→ℝ) (W : ℕ→ℕ→Ω→ℝ) (W₀ : ℕ→Ω→ℝ)
    (C : ℝ) (hC : 0≤C) (hZ : ∀ n,Integrable (Z n) μ) (hZ₀ : Integrable Z₀ μ)
    (hW : ∀ S n,Integrable (W S n) μ) (hW₀ : ∀ S,Integrable (W₀ S) μ)
    (bZ : ∀ n ω, |Z n ω|≤C) (bZ₀ : ∀ ω,|Z₀ ω|≤C)
    (bW : ∀ S n ω,|W S n ω|≤C) (bW₀ : ∀ S ω,|W₀ S ω|≤C)
    (hWin : ∀ S,Tendsto (fun n => ∫ ω,W S n ω ∂μ) atTop (𝓝 (∫ ω,W₀ S ω ∂μ)))
    (hCut : ∀ δ>0,∃ (S : ℕ) (A₀ : Set Ω) (A : ℕ→Set Ω),MeasurableSet A₀ ∧ μ A₀≤δ ∧ (∀ ω∉A₀,Z₀ ω=W₀ S ω) ∧
      ∀ᶠ n in atTop,MeasurableSet (A n) ∧ μ (A n)≤δ ∧ (∀ ω∉A n,Z n ω=W S n ω)) :
    Tendsto (fun n => ∫ ω,Z n ω ∂μ) atTop (𝓝 (∫ ω,Z₀ ω ∂μ)) := by
  apply tendsto_of_two_deletion_errors _ _ (fun S n => ∫ ω,W S n ω ∂μ)
    (fun S => ∫ ω,W₀ S ω ∂μ) hWin
  intro ε hε
  let δ : ℝ≥0∞ := ENNReal.ofReal (ε/(2*C+1))
  have hδ : 0<δ := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨S,A₀,A,ha₀,hμ₀,he₀,he⟩ := hCut δ hδ
  have hB (B : Set Ω) (hB : μ B≤δ) : 2*C*μ.real B≤ε := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0≤2*C)
    have hEq : (ε/(2*C+1))*(2*C+1)=ε := div_mul_cancel₀ _ (by positivity)
    change 2*C*(μ B).toReal≤ε
    nlinarith [show 0≤ε/(2*C+1) by positivity]
  refine ⟨S,?_,?_⟩
  · rw [abs_sub_comm]
    exact (integral_difference_on_bad_set μ Z₀ (W₀ S) hZ₀ (hW₀ S) C hC bZ₀ (bW₀ S) A₀ ha₀ he₀).trans (hB A₀ hμ₀)
  · filter_upwards [he] with n hn
    exact (integral_difference_on_bad_set μ (Z n) (W S n) (hZ n) (hW S n) C hC (bZ n) (bW S n)
      (A n) hn.1 hn.2.2).trans (hB (A n) hn.2.1)
end MakWindow
