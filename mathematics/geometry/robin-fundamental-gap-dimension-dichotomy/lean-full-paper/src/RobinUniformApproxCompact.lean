import RobinAmbientApproximation
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {E : Type*} [PseudoMetricSpace E]
theorem cauchy_of_uniform_convergent_approx (u : ℕ→E)
    (h : ∀ η : ℝ,0<η→∃ v : ℕ→E,∃ y : E,Tendsto v atTop (𝓝 y) ∧ ∀ n,dist (u n) (v n)≤η) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨v,y,hv,hU⟩:=h (ε/4) (by positivity)
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hv (ε/4) (by positivity)
  refine ⟨N,fun n hn m hm=>?_⟩
  have h1 := hN n hn
  have h2 := hN m hm
  have H := (dist_triangle (u n) (v n) (u m)).trans
    (add_le_add_left ((dist_triangle (v n) y (u m)).trans
      (add_le_add_left (dist_triangle y (v m) (u m)) _)) _)
  rw [dist_comm y (v m),dist_comm (v m) (u m)] at H
  linarith [hU n,hU m]
#print axioms cauchy_of_uniform_convergent_approx
end RobinFull
