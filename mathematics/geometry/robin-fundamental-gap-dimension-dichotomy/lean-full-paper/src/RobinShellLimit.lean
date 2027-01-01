import RobinShellGreen
import EndoRoomExcess
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}

theorem shell_cutoff_point_limit (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (x : Point dim) :
    Tendsto (fun ε : ℝ=>shellCutoff K c ε x) (𝓝[>](0:ℝ))
      (𝓝 (K.carrier.indicator (fun _=>1) x)) := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>](0:ℝ),0<ε := self_mem_nhdsWithin
  by_cases hx : x∈K.carrier
  · rw [indicator_of_mem hx]
    apply tendsto_const_nhds.congr'
    have hG : 0<1-centeredGauge K c x := sub_pos.mpr ((centered_gauge_interior K hc x).2 hx)
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>](0:ℝ), ε<1-centeredGauge K c x :=
      nhdsWithin_le_nhds (Iio_mem_nhds hG)
    filter_upwards [hpos,hsmall] with ε hp hs
    exact (shell_cutoff_one K c hp (by linarith)).symm
  · rw [indicator_of_notMem hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos] with ε hp
    exact (shell_cutoff_outside K hc hp hx).symm

theorem shell_cutoff_integral_limit (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {g : Point dim→ℝ} (hg : Integrable g) :
    Tendsto (fun ε : ℝ=>∫ x, shellCutoff K c ε x * g x) (𝓝[>](0:ℝ))
      (𝓝 (∫ x in K.carrier,g x)) := by
  rw [←integral_indicator K.open_carrier.measurableSet]
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖g x‖)
  · exact Eventually.of_forall (fun ε=>
      let ⟨L,hL⟩:=shell_cutoff_lipschitz K hc ε
      hL.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · exact Eventually.of_forall (fun ε=>ae_of_all _ fun x=>by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (shell_cutoff_bounds K c ε x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (shell_cutoff_bounds K c ε x).2)
  · exact hg.norm
  · exact ae_of_all _ (fun x=>by
      have H:=(shell_cutoff_point_limit K hc x).mul_const (g x)
      convert H using 2
      by_cases hx : x∈K.carrier <;> simp [hx])

#print axioms shell_cutoff_point_limit
#print axioms shell_cutoff_integral_limit
end RobinFull
