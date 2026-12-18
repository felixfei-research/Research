import HardyProjection

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace HardyChaos
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ : Measure Ω₁} {ν : Measure Ω₂}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

noncomputable def projectionLp (μ : Measure Ω₁) (ν : Measure Ω₂) :
    Lp ℝ 2 (μ.prod ν) → Lp ℝ 2 (μ.prod ν) :=
  fun f => condExpL2 ℝ ℝ firstNoise_le f

theorem projectionLp_continuous :
    Continuous (projectionLp μ ν) :=
  continuous_subtype_val.comp (condExpL2 ℝ ℝ firstNoise_le).continuous

theorem projectionLp_version {f G : Ω₁×Ω₂→ℝ} (hf : MemLp f 2 (μ.prod ν))
    (hG : MemLp G 2 (μ.prod ν)) (h : G =ᵐ[μ.prod ν] (μ.prod ν)[f|firstNoise]) :
    projectionLp μ ν (hf.toLp f) = hG.toLp G := by
  apply Lp.ext
  exact (hf.condExpL2_ae_eq_condExp (𝕜:=ℝ) firstNoise_le).trans
    (h.symm.trans hG.coeFn_toLp.symm)

theorem ordered_l2_noise_mixture
    (n : ℕ→ℕ) (terms : ∀ j, Fin (n j)→OrderedStepTerm μ ν) (γ η : ℝ)
    {f G : Ω₁×Ω₂→ℝ}
    (hf : MemLp f 2 (μ.prod ν)) (hG : MemLp G 2 (μ.prod ν))
    (hI : ∀ j i,Integrable (((terms j) i).mixed γ η) (μ.prod ν))
    (hLeft : ∀ j i q,Measurable (((terms j) i).left q))
    (hMix : ∀ j,MemLp (OrderedStepTerm.sumMixed (terms j) γ η) 2 (μ.prod ν))
    (hPure : ∀ j,MemLp (fun z : Ω₁×Ω₂ => OrderedStepTerm.sumProjected (terms j) γ z.1) 2 (μ.prod ν))
    (hMixLim : Tendsto (fun j => (hMix j).toLp _) atTop (𝓝 (hf.toLp f)))
    (hPureLim : Tendsto (fun j => (hPure j).toLp _) atTop (𝓝 (hG.toLp G))) :
    G =ᵐ[μ.prod ν] (μ.prod ν)[f|firstNoise] := by
  have he j := projectionLp_version (hMix j) (hPure j)
    (ordered_sum_condExp (terms j) γ η (hI j) (hLeft j))
  have ht : Tendsto (fun j => projectionLp μ ν ((hMix j).toLp _)) atTop
      (𝓝 (projectionLp μ ν (hf.toLp f))) := (projectionLp_continuous.continuousAt.tendsto).comp hMixLim
  have ht' : Tendsto (fun j => projectionLp μ ν ((hMix j).toLp _)) atTop (𝓝 (hG.toLp G)) :=
    hPureLim.congr' (Filter.Eventually.of_forall (fun j => (he j).symm))
  have hEq := tendsto_nhds_unique ht ht'
  exact hG.coeFn_toLp.symm.trans ((show (fun z => (hG.toLp G) z) =ᵐ[μ.prod ν]
    (fun z => (projectionLp μ ν (hf.toLp f)) z) by rw [hEq]).trans
    (hf.condExpL2_ae_eq_condExp (𝕜:=ℝ) firstNoise_le))

end HardyChaos
