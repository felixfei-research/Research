import SemidiskFirstMode
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped Topology

def diameterFlux (k j x : ℝ) :=
  deriv (fun t => normalizedMode k j (x,t)) 0

theorem diameterFlux_at_midpoint (k j : ℝ) :
    diameterFlux k j 0 = k/(2*normFactor k j) := by
  unfold diameterFlux normalizedMode
  rw [((flat_midpoint_deriv k).div_const _).deriv]
  ring

theorem diameterFlux_formula {k j x : ℝ} (hx : x≠0) :
    diameterFlux k j x = (j1 (k*x)/x)/normFactor k j := by
  unfold diameterFlux normalizedMode
  rw [((flat_trace_deriv k x hx).div_const _).deriv]
  rcases lt_or_gt_of_ne hx with h|h
  · rw [abs_of_neg h,mul_neg,j1_odd,neg_div_neg_eq]
  · rw [abs_of_pos h]

theorem diameterFlux_continuous_midpoint (k j : ℝ) :
    ContinuousAt (diameterFlux k j) 0 := by
  rw [continuousAt_iff_punctured_nhds]
  have D := (scaled_j1_deriv k 0).tendsto_slope_zero
  have D' : Tendsto (fun t => j1 (k*t)/t) (𝓝[≠] (0:ℝ)) (𝓝 (k/2)) := by
    simpa only [mul_zero, j1_zero, j1p_zero, zero_add,sub_zero,smul_eq_mul,
      div_eq_mul_inv,mul_comm,one_mul] using D
  have K := D'.div_const (normFactor k j)
  have E : (fun t => (j1 (k*t)/t)/normFactor k j) =ᶠ[𝓝[≠] (0:ℝ)] diameterFlux k j := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (diameterFlux_formula (show x≠0 from hx)).symm
  rw [diameterFlux_at_midpoint]
  convert K.congr' E using 1
  ring_nf

/-- Every threshold strictly below the model's midpoint flux is exceeded on a whole
positive-length subinterval of its diameter, not merely at the midpoint. -/
theorem midpoint_peak_positive_length {k j R q : ℝ} (hR : 0<R)
    (hq : q < k/(2*normFactor k j)) :
    ∃ δ > 0, δ≤R ∧ ∀ x∈Ioo (-δ) δ, q < diameterFlux k j x := by
  have M : ∀ᶠ x in 𝓝 (0:ℝ), q<diameterFlux k j x :=
    (diameterFlux_continuous_midpoint k j) (Ioi_mem_nhds (by rwa [diameterFlux_at_midpoint]))
  obtain ⟨ε,he,H⟩ := Metric.eventually_nhds_iff_ball.mp M
  refine ⟨min R ε,lt_min hR he,min_le_left _ _,?_⟩
  intro x hx
  apply H
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  have K := min_le_right R ε
  exact ⟨by linarith [hx.1],hx.2.trans_le K⟩

#print axioms diameterFlux_continuous_midpoint
#print axioms midpoint_peak_positive_length
