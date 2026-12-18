import HardyL2Projection

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace HardyChaos

noncomputable def clippedMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω→ℝ) : ℝ :=
  ∫ ω, min (f ω) 1 ∂μ

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem clippedMean_mono_condExp {m : MeasurableSpace Ω} (hm : m≤m₀)
    {f g : Ω→ℝ} (hf : Integrable f μ)
    (h : g =ᵐ[μ] @condExp Ω ℝ m m₀ _ _ _ μ f) :
    @clippedMean Ω m₀ μ f≤ @clippedMean Ω m₀ μ g := by
  let f' : Ω→ℝ := fun ω => min (f ω) 1
  have hf' : Integrable f' μ := hf.inf (integrable_const 1)
  have h₁ := condExp_mono (m:=m) (m₀:=m₀) hf' hf (Filter.Eventually.of_forall (fun ω => min_le_left _ _))
  have h₂ := condExp_mono (m:=m) (m₀:=m₀) hf' (integrable_const (1:ℝ)) (Filter.Eventually.of_forall (fun ω => min_le_right _ _))
  have hOne : @condExp Ω ℝ m m₀ _ _ _ μ (fun _ : Ω => (1:ℝ)) = fun _ => 1 := condExp_const hm _
  rw [hOne] at h₂
  have hle : @condExp Ω ℝ m m₀ _ _ _ μ f' ≤ᵐ[μ] fun ω => min (g ω) 1 := by
    filter_upwards [h₁,h₂,h] with ω h₁ h₂ hω
    exact le_min (h₁.trans_eq hω.symm) h₂
  have hg : Integrable g μ := integrable_condExp.congr h.symm
  have hInt := integral_mono_ae integrable_condExp (hg.inf (integrable_const 1)) hle
  rw [integral_condExp hm] at hInt
  exact hInt

theorem clippedMean_nonneg (f : Ω→ℝ) (hf : 0≤ᵐ[μ] f) : 0≤clippedMean μ f := by
  apply integral_nonneg_of_ae
  exact hf.mono (fun ω h => le_min h zero_le_one)

theorem clippedMean_upper {f : Ω→ℝ} (hf : Integrable f μ) (hm : Measurable f) {ε : ℝ} (heps : 0≤ε) :
    clippedMean μ f≤ ε + μ.real {ω | ε≤f ω} := by
  let E := {ω | ε≤f ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hm
  have h := integral_mono (hf.inf (integrable_const (1:ℝ)))
    ((integrable_const ε).add ((integrable_const (1:ℝ)).indicator hE)) (fun ω => by
      change min (f ω) 1≤ ε+E.indicator (fun _ => 1) ω
      by_cases hω : ω∈E
      · rw [indicator_of_mem hω]
        have f1 := min_le_right (f ω) (1:ℝ)
        linarith
      · rw [indicator_of_notMem hω,add_zero]
        exact (min_le_left _ _).trans (le_of_not_ge hω))
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const ε) ((integrable_const (1:ℝ)).indicator hE),
    integral_const,integral_indicator hE,setIntegral_const] at h
  simpa [clippedMean, E, smul_eq_mul] using h

theorem clippedMean_lower_event {f : Ω→ℝ} (hf : Integrable f μ) (hm : Measurable f)
    (hf0 : 0≤ᵐ[μ] f) (ε : ℝ) :
    min ε 1 * μ.real {ω | ε≤f ω} ≤ clippedMean μ f := by
  let E := {ω | ε≤f ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hm
  have he : ∀ᵐ ω ∂μ, E.indicator (fun _ => min ε 1) ω ≤ min (f ω) 1 := by
    filter_upwards [hf0] with ω hω
    by_cases h : ω∈E
    · rw [indicator_of_mem h]
      exact min_le_min h le_rfl
    · rw [indicator_of_notMem h]
      exact le_min hω zero_le_one
  have hh := integral_mono_ae ((integrable_const (min ε 1)).indicator hE)
    (hf.inf (integrable_const (1:ℝ))) he
  rw [integral_indicator hE,setIntegral_const] at hh
  simpa [clippedMean,E,smul_eq_mul,mul_comm] using hh

theorem clippedMean_tendsto_zero_of_event_tendsto_zero {I : Type*} (l : Filter I)
    (f : I→Ω→ℝ) (hm : ∀ i,Measurable (f i)) (hI : ∀ i,Integrable (f i) μ)
    (hN : ∀ i,0≤ᵐ[μ] f i)
    (he : ∀ ε : ℝ,0<ε → Tendsto (fun i => μ.real {ω | ε≤f i ω}) l (𝓝 0)) :
    Tendsto (fun i => clippedMean μ (f i)) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun i => ha.trans_le (clippedMean_nonneg μ _ (hN i)))
  · intro a ha
    have hε : 0<a/2 := by positivity
    filter_upwards [(he (a/2) hε).eventually_lt_const hε] with i hi
    have hh := clippedMean_upper μ (hI i) (hm i) hε.le
    linarith only [hh,hi]

theorem event_tendsto_zero_of_clippedMean_tendsto_zero {I : Type*} (l : Filter I)
    (f : I→Ω→ℝ) (hm : ∀ i,Measurable (f i)) (hI : ∀ i,Integrable (f i) μ)
    (hN : ∀ i,0≤ᵐ[μ] f i)
    (he : Tendsto (fun i => clippedMean μ (f i)) l (𝓝 0)) :
    ∀ ε : ℝ,0<ε → Tendsto (fun i => μ.real {ω | ε≤f i ω}) l (𝓝 0) := by
  intro ε hε
  have hε' : 0<min ε (1:ℝ) := lt_min hε one_pos
  apply squeeze_zero (g:=fun i => clippedMean μ (f i) / min ε 1) (fun _ => ENNReal.toReal_nonneg)
    (fun i => (le_div_iff₀ hε').mpr (by
      rw [mul_comm]
      exact clippedMean_lower_event μ (hI i) (hm i) (hN i) ε))
  simpa using he.div_const (min ε 1)

end
end HardyChaos
