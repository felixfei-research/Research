import RobinScaleTraceSmooth
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology
namespace RobinFull
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [T2Space F]
theorem eq_cont_of_limit (f g : E→F) (hf : Continuous f) (hg : Continuous g)
    (v : ℕ→E) (u : E) (h : Tendsto v atTop (𝓝 u)) (he : ∀ n,f (v n)=g (v n)) : f u=g u := by
  have H1 := hf.continuousAt.tendsto.comp h
  have H2 := hg.continuousAt.tendsto.comp h
  have HH : f ∘ v=g ∘ v := funext he
  rw [HH] at H1
  exact tendsto_nhds_unique H1 H2
#print axioms eq_cont_of_limit
end RobinFull
