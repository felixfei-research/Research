import LiebActualAllSlotJointGraph

/-! Exact continuity of true scalar squared L² energies and difference
energies, with actual MemLp representatives. This will realize the
manuscript E from full physical root graph values and jets. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {X : Type*} [MeasurableSpace X]

theorem actual_scalar_L2_normsq (μ : Measure X) (f : X→ℝ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2=∫ x,(f x)^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem actual_scalar_squared_energy_continuity (μ : Measure X) (f : ℕ→X→ℝ) (f0 : X→ℝ)
    (hf : ∀ n,MemLp (f n) 2 μ) (hf0 : MemLp f0 2 μ)
    (hS : Tendsto (fun n=>∫ x,(f n x-f0 x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(f n x)^2 ∂μ) atTop (𝓝 (∫ x,(f0 x)^2 ∂μ)) := by
  have h := actual_toLp_strong_from_squared_integral μ f f0 hf hf0
    (by simpa only [Real.norm_eq_abs,sq_abs] using hS)
  have ht := h.norm.pow 2
  simpa only [actual_scalar_L2_normsq] using ht

theorem actual_scalar_L2_difference_strong (μ : Measure X) (f g : ℕ→X→ℝ) (f0 g0 : X→ℝ)
    (hf : ∀ n,MemLp (f n) 2 μ) (hg : ∀ n,MemLp (g n) 2 μ) (hf0 : MemLp f0 2 μ) (hg0 : MemLp g0 2 μ)
    (hF : Tendsto (fun n=>∫ x,(f n x-f0 x)^2 ∂μ) atTop (𝓝 0))
    (hG : Tendsto (fun n=>∫ x,(g n x-g0 x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,((f n x-g n x)-(f0 x-g0 x))^2 ∂μ) atTop (𝓝 0) := by
  have h := actual_L2_subtract_limits μ f g f0 g0
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hf n).sub hf0).aestronglyMeasurable).mp ((hf n).sub hf0))
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hg n).sub hg0).aestronglyMeasurable).mp ((hg n).sub hg0))
    (fun n=>(memLp_two_iff_integrable_sq_norm (((hf n).sub (hg n)).sub (hf0.sub hg0)).aestronglyMeasurable).mp (((hf n).sub (hg n)).sub (hf0.sub hg0)))
    (by simpa only [Real.norm_eq_abs,sq_abs] using hF) (by simpa only [Real.norm_eq_abs,sq_abs] using hG)
  simpa only [Real.norm_eq_abs,sq_abs] using h

theorem actual_scalar_L2_difference_energy_continuity (μ : Measure X) (f g : ℕ→X→ℝ) (f0 g0 : X→ℝ)
    (hf : ∀ n,MemLp (f n) 2 μ) (hg : ∀ n,MemLp (g n) 2 μ) (hf0 : MemLp f0 2 μ) (hg0 : MemLp g0 2 μ)
    (hF : Tendsto (fun n=>∫ x,(f n x-f0 x)^2 ∂μ) atTop (𝓝 0))
    (hG : Tendsto (fun n=>∫ x,(g n x-g0 x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(f n x-g n x)^2 ∂μ) atTop (𝓝 (∫ x,(f0 x-g0 x)^2 ∂μ)) :=
  actual_scalar_squared_energy_continuity μ (fun n x=>f n x-g n x) (fun x=>f0 x-g0 x)
    (fun n=>(hf n).sub (hg n)) (hf0.sub hg0) (actual_scalar_L2_difference_strong μ f g f0 g0 hf hg hf0 hg0 hF hG)

#print axioms actual_scalar_L2_normsq
#print axioms actual_scalar_squared_energy_continuity
#print axioms actual_scalar_L2_difference_strong
#print axioms actual_scalar_L2_difference_energy_continuity
end LiebFiniteSpinSewing
