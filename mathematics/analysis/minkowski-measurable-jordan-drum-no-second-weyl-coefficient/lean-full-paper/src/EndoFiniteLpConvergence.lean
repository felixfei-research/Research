import EndoCutoffUniform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_finiteLp_convergence {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : ℕ→α→ℝ) (g : α→ℝ) (hf : ∀ n,MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (C : ℝ) (hC : 0≤C)
    (hB : ∀ n,∀ᵐ x ∂μ, ‖f n x-g x‖≤C)
    (hL : ∀ᵐ x ∂μ, ∀ᶠ n in atTop,f n x=g x) :
    Tendsto (fun n=>(hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have H := tendsto_integral_of_dominated_convergence (μ:=μ)
    (bound:=fun _=>C^2) (F:=fun n x=>(f n x-g x)^2) (f:=fun _=>0)
    (fun n=>((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).pow 2)
    (integrable_const _) (fun n=>by
      filter_upwards [hB n] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have H := (sq_le_sq₀ (norm_nonneg _) hC).mpr hx
      simpa [Real.norm_eq_abs,sq_abs] using H)
    (by filter_upwards [hL] with x hx
        apply tendsto_const_nhds.congr'
        exact hx.mono fun n h=>by simp [h])
  rw [integral_zero] at H
  have hNorm : ∀ n,‖(hf n).toLp (f n)-hg.toLp g‖^2=∫ x,(f n x-g x)^2 ∂μ := by
    intro n
    rw [←MemLp.toLp_sub,endo_memLp_norm_sq]
    rfl
  simp_rw [←hNorm] at H
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp H (ε^2) (sq_pos_of_pos hε)
  refine ⟨N,fun n hn=>?_⟩
  have HH:=hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)] at HH
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp HH

#print axioms endo_finiteLp_convergence
end EndoConnected
