import RobinMeasurePullLp
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem measure_pull_toLp (μ : Measure X) (ν : Measure Y) (T : Y→X)
    (hm : Measurable T) {C : ℝ} (hC : 0≤C)
    (hmap : Measure.map T ν=ENNReal.ofReal C • μ)
    {f : X→ℝ} {g : Y→ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν)
    (hfg : f ∘ T=ᵐ[ν]g) :
    measurePullCLM μ ν T hm hC hmap (hf.toLp f)=hg.toLp g := by
  apply Lp.ext
  have H := measure_pull_congr μ ν T hm hmap hf.coeFn_toLp
  filter_upwards [measure_pull_ae μ ν T hm hC hmap (hf.toLp f),H,hfg,hg.coeFn_toLp] with z h1 h2 h3 h4
  exact h1.trans (h2.trans (h3.trans h4.symm))
#print axioms measure_pull_toLp
end RobinFull
