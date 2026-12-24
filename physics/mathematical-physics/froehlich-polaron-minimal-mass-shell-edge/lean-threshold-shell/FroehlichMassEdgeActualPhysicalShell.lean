/-
The physical three-dimensional Haar shell used at the cutoff-free
Fröhlich threshold. Its exact cubic volume is retained, including a
strict positive reference shell. No radial test density is substituted.
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

open Set Filter MeasureTheory Metric
open scoped ENNReal

noncomputable section
namespace FroehlichMassEdge

abbrev Momentum := EuclideanSpace ℝ (Fin 3)

def shell (r : ℝ) : Set Momentum :=
  ball 0 (2*r) \ ball 0 r

def shellUnitMass : ℝ := (volume : Measure Momentum).real (shell 1)

theorem shell_measurable (r : ℝ) : MeasurableSet (shell r) :=
  measurableSet_ball.diff measurableSet_ball

theorem shell_finite (r : ℝ) : (volume : Measure Momentum) (shell r) < ⊤ :=
  (measure_mono (show shell r ⊆ ball 0 (2*r) from fun _ hx => hx.1)).trans_lt measure_ball_lt_top

theorem mem_shell (r : ℝ) (x : Momentum) :
    x ∈ shell r ↔ r ≤ ‖x‖ ∧ ‖x‖ < 2*r := by
  simp only [shell,Set.mem_diff,mem_ball,dist_zero_right,not_lt, and_comm]

theorem positive_shell_unit_mass : 0 < shellUnitMass := by
  let e : Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let p : Momentum := (3/2 : ℝ) • e
  have he : ‖e‖ = 1 := by
    simp [e,EuclideanSpace.norm_single]
  have hp : ‖p‖ = 3/2 := by
    dsimp only [p]
    rw [norm_smul,he,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 3/2),mul_one]
  have hSub : ball p (1/4) ⊆ shell 1 := by
    intro x hx
    rw [mem_ball,dist_eq_norm] at hx
    have hu := norm_add_le (x-p) p
    have hl := norm_add_le (p-x) x
    rw [sub_add_cancel,hp] at hu
    rw [sub_add_cancel,norm_sub_rev p x,hp] at hl
    rw [mem_shell]
    constructor <;> linarith
  have hPos : 0 < (volume : Measure Momentum) (shell 1) :=
    (Metric.measure_ball_pos volume p (by norm_num : (0:ℝ) < 1/4)).trans_le (measure_mono hSub)
  exact ENNReal.toReal_pos hPos.ne' (shell_finite 1).ne

theorem shell_dilation_mem (r : ℝ) (hr : 0 < r) (x : Momentum) :
    r⁻¹ • x ∈ shell 1 ↔ x ∈ shell r := by
  have hn : ‖r⁻¹ • x‖ = ‖x‖/r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),div_eq_mul_inv,mul_comm]
  rw [mem_shell,mem_shell,hn,le_div_iff₀ hr,div_lt_iff₀ hr,one_mul,mul_one]

theorem actual_shell_volume (r : ℝ) (hr : 0 < r) :
    (volume : Measure Momentum).real (shell r) = r^3*shellUnitMass := by
  have hDim : Module.finrank ℝ Momentum = 3 := by simp [Momentum]
  let f : Momentum → ℝ := (shell 1).indicator (fun _ => 1)
  have he (x : Momentum) : (shell r).indicator (fun _ : Momentum => (1:ℝ)) x =
      f (r⁻¹ • x) := by
    by_cases hx : x ∈ shell r
    · have hy := (shell_dilation_mem r hr x).2 hx
      simp [f,hx,hy]
    · have hy : ¬ r⁻¹ • x ∈ shell 1 := fun hy => hx ((shell_dilation_mem r hr x).1 hy)
      simp [f,hx,hy]
  have hs (s : ℝ) :
      (∫ x, (shell s).indicator (fun _ : Momentum => (1:ℝ)) x) =
        (volume : Measure Momentum).real (shell s) := by
    rw [integral_indicator (shell_measurable s),setIntegral_const,smul_eq_mul,mul_one]
  calc
    _ = ∫ x, (shell r).indicator (fun _ : Momentum => (1:ℝ)) x := (hs r).symm
    _ = ∫ x, f (r⁻¹ • x) := integral_congr_ae (Eventually.of_forall he)
    _ = r^3*(∫ x, f x) := by
      simpa only [hDim,smul_eq_mul] using
        Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Momentum) f hr.le
    _ = _ := congrArg (fun m : ℝ => r^3*m) (hs 1)

/-- A lower bound on an actual Haar shell gives the corresponding lower
bound on total L² mass. Null sets are handled before the integral. -/
theorem shell_mass_from_ae_lower (r : ℝ) (hr : 0 < r) (c : ℝ) (f : Momentum → ℝ)
    (hf : Integrable f) (hn : ∀ᵐ x : Momentum ∂volume, 0 ≤ f x)
    (hLower : ∀ᵐ x ∂(volume : Measure Momentum).restrict (shell r), c ≤ f x) :
    c*r^3*shellUnitMass ≤ ∫ x, f x := by
  have hI : IntegrableOn (fun _ : Momentum => c) (shell r) volume :=
    integrableOn_const (shell_finite r).ne
  have h₁ := integral_mono_ae (μ := volume.restrict (shell r)) hI hf.integrableOn hLower
  have h₂ : (∫ x in shell r, f x) ≤ ∫ x, f x := setIntegral_le_integral hf hn
  have h₃ : (∫ _x in shell r, c) = c*r^3*shellUnitMass := by
    rw [setIntegral_const,smul_eq_mul,actual_shell_volume r hr]
    ring
  rw [h₃] at h₁
  exact h₁.trans h₂

end FroehlichMassEdge

#print axioms FroehlichMassEdge.actual_shell_volume
#print axioms FroehlichMassEdge.shell_mass_from_ae_lower
