import RobinContinuousLocalGlue
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RobinFull
theorem continuousOn_ae_zero_open {U : Set ℝ} (hU : IsOpen U) {F : ℝ→ℝ}
    (hF : ContinuousOn F U) (h : ∀ᵐ x ∂volume.restrict U,F x=0) : ∀ x∈U,F x=0 := by
  intro x hx
  by_contra hn
  have hC := (hF x hx).continuousAt (hU.mem_nhds hx)
  have hN : {y|F y≠0}∈𝓝 x:=hC.eventually_ne hn
  obtain ⟨r,hr,hB⟩:=Metric.mem_nhds_iff.mp (inter_mem hN (hU.mem_nhds hx))
  have hR : Metric.ball x r⊆U:=fun y hy=>(hB hy).2
  have hZ:=ae_restrict_of_ae_restrict_of_subset hR h
  have hB0 : volume (Metric.ball x r)=0 := by
    have hE : ∀ᵐ y ∂volume.restrict (Metric.ball x r), False := by
      filter_upwards [hZ,ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hz
      exact (hB hz).1 hy
    have h0:=ae_iff.mp hE
    simpa using h0
  exact (ne_of_gt (Metric.isOpen_ball.measure_pos (volume:Measure ℝ) ⟨x,Metric.mem_ball_self hr⟩)) hB0
#print axioms continuousOn_ae_zero_open
end RobinFull
