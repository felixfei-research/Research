import HardyExtinction
import HardyIsonormalLaw

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace HardyChaos

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable (μ : Measure Ω₁) (ν : Measure Ω₂)

structure OrderedBallMassCoupling (γ : ℝ) (critical : Ω₁×Ω₂→ℝ) (subcritical : Ω₁→ℝ) where
  n : ℕ→ℕ
  terms : (j : ℕ)→Fin (n j)→OrderedStepTerm μ ν
  criticalMem : MemLp critical 2 (μ.prod ν)
  subcriticalMem : MemLp (fun z : Ω₁×Ω₂ => subcritical z.1) 2 (μ.prod ν)
  mixedTermInt : ∀ j i,Integrable (((terms j) i).mixed γ (Real.sqrt (1-γ^2))) (μ.prod ν)
  leftMeas : ∀ j i q,Measurable (((terms j) i).left q)
  mixedMem : ∀ j,MemLp (OrderedStepTerm.sumMixed (terms j) γ (Real.sqrt (1-γ^2))) 2 (μ.prod ν)
  projectedMem : ∀ j,MemLp (fun z : Ω₁×Ω₂ => OrderedStepTerm.sumProjected (terms j) γ z.1) 2 (μ.prod ν)
  criticalLimit : Tendsto (fun j => (mixedMem j).toLp _) atTop (𝓝 (criticalMem.toLp critical))
  subcriticalLimit : Tendsto (fun j => (projectedMem j).toLp _) atTop
    (𝓝 (subcriticalMem.toLp (fun z : Ω₁×Ω₂ => subcritical z.1)))

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem actual_ordered_ball_projection {γ : ℝ} {critical : Ω₁×Ω₂→ℝ} {subcritical : Ω₁→ℝ}
    (h : OrderedBallMassCoupling μ ν γ critical subcritical) :
    (fun z : Ω₁×Ω₂ => subcritical z.1)=ᵐ[μ.prod ν] (μ.prod ν)[critical|firstNoise] :=
  ordered_l2_noise_mixture h.n h.terms γ (Real.sqrt (1-γ^2))
    h.criticalMem h.subcriticalMem h.mixedTermInt h.leftMeas h.mixedMem h.projectedMem
    h.criticalLimit h.subcriticalLimit

theorem hardy_unit_ball_extinction_of_ordered_solution
    {a a₀ : ℝ} (ha₀ : 0<a₀) (haa : a₀<a)
    (critical : ℝ→Ω₁×Ω₂→ℝ) (subcritical : ℝ→Ω₁→ℝ)
    (hC : ∀ t,Measurable (critical t)) (hS : ∀ t,Measurable (subcritical t))
    (hC0 : ∀ t,0≤ᵐ[μ.prod ν] critical t) (hS0 : ∀ t,0≤ᵐ[μ] subcritical t)
    (hApprox : ∀ t,OrderedBallMassCoupling μ ν (a₀/a) (critical t) (subcritical t))
    (hSubcritical : ∀ ε : ℝ,0<ε →
      Tendsto (fun t : ℝ => μ.real {ω | ε≤subcritical t ω}) atTop (𝓝 0)) :
    (a₀/a)^2+(Real.sqrt (1-(a₀/a)^2))^2=1 ∧
    ∀ ε : ℝ,0<ε → Tendsto (fun t : ℝ => (μ.prod ν).real {z | ε≤critical t z}) atTop (𝓝 0) := by
  have ha : 0<a := ha₀.trans haa
  have hγ : 0<a₀/a := div_pos ha₀ ha
  have hγ' : a₀/a<1 := (div_lt_one ha).mpr haa
  have hγ2 : (a₀/a)^2≤1 := by simpa using pow_le_pow_left₀ hγ.le hγ'.le 2
  refine ⟨by rw [Real.sq_sqrt (sub_nonneg.mpr hγ2)]; ring,?_⟩
  let S t (z : Ω₁×Ω₂) := subcritical t z.1
  have hSC t : Measurable (S t) := (hS t).comp measurable_fst
  have hSInt t : Integrable (S t) (μ.prod ν) := (hApprox t).subcriticalMem.integrable (by norm_num)
  have hCInt t : Integrable (critical t) (μ.prod ν) := (hApprox t).criticalMem.integrable (by norm_num)
  have hS0' (t : ℝ) : 0≤ᵐ[μ.prod ν] S t :=
    (measurePreserving_fst (μ:=μ) (ν:=ν)).quasiMeasurePreserving.ae (hS0 t)
  have hSe ε (hε : 0<ε) : Tendsto (fun t : ℝ => (μ.prod ν).real {z | ε≤S t z}) atTop (𝓝 0) := by
    apply (hSubcritical ε hε).congr'
    filter_upwards with t
    unfold Measure.real
    rw [← (measurePreserving_fst (μ:=μ) (ν:=ν)).measure_preimage
      (measurableSet_le measurable_const (hS t)).nullMeasurableSet]
    rfl
  have hClipS := clippedMean_tendsto_zero_of_event_tendsto_zero (μ.prod ν) atTop S hSC hSInt hS0' hSe
  have hClipC : Tendsto (fun t : ℝ => clippedMean (μ.prod ν) (critical t)) atTop (𝓝 0) :=
    squeeze_zero (fun t => clippedMean_nonneg (μ.prod ν) _ (hC0 t))
      (fun t => clippedMean_mono_condExp (μ.prod ν) firstNoise_le (hCInt t)
        (actual_ordered_ball_projection μ ν (hApprox t))) hClipS
  exact event_tendsto_zero_of_clippedMean_tendsto_zero (μ.prod ν) atTop critical hC hCInt hC0 hClipC

end HardyChaos
