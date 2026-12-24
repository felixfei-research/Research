import SKPankovTerminalActualPseudogap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A bounded-magnetization, integrable-γ cavity trajectory has an actual
terminal value. This discharges the terminal a.s. convergence input
from the additive-noise integral equation and continuity of its driver. -/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace SKPankov
noncomputable section

theorem actual_cavity_path_integrable_drift_terminal
    (γ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (X W : ℝ → ℝ)
    (hγ : IntegrableOn γ (Icc (0:ℝ) 1))
    (hm : AEStronglyMeasurable (fun r => m r (X r)) ((volume : Measure ℝ).restrict (Icc 0 1)))
    (hmB : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Icc 0 1)), |m r (X r)|≤1)
    (hW : ContinuousOn W (Icc 0 1))
    (hEq : ∀ r ∈ Ico (0:ℝ) 1, X r = W r + ∫ v in (0:ℝ)..r, γ v * m v (X v)) :
    Tendsto X (𝓝[Ico 0 1] (1:ℝ))
      (𝓝 (W 1 + ∫ v in (0:ℝ)..1, γ v * m v (X v))) := by
  let b (v : ℝ) := γ v * m v (X v)
  have hb : IntegrableOn b (Icc 0 1) := by
    apply Integrable.mono hγ (hγ.aestronglyMeasurable.mul hm)
    filter_upwards [hmB] with v hv
    change ‖γ v * m v (X v)‖ ≤ ‖γ v‖
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hv
  have hbU : IntegrableOn b (uIcc (0:ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hb
  have hp : ContinuousOn (fun r => ∫ v in (0:ℝ)..r, b v) (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hbU
  have hcont : ContinuousOn (fun r => W r + ∫ v in (0:ℝ)..r, b v) (Icc 0 1) := hW.add hp
  have hlim := hcont 1 (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have hsub : Ico (0:ℝ) 1 ⊆ Icc 0 1 := fun _ h => ⟨h.1,h.2.le⟩
  have hlimit : Tendsto (fun r => W r + ∫ v in (0:ℝ)..r, b v)
      (𝓝[Ico 0 1] (1:ℝ)) (𝓝 (W 1 + ∫ v in (0:ℝ)..1, b v)) :=
    hlim.tendsto.mono_left (nhdsWithin_mono _ hsub)
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hEq r hr).symm

/-- For a.e. actual trajectories satisfying the cavity integral equation,
their values along every preterminal sequence converge to the actual
terminal random value defined by the integral up to one. -/
theorem actual_cavity_diffusion_ae_terminal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (X W : Ω → ℝ → ℝ)
    (hγ : IntegrableOn γ (Icc (0:ℝ) 1))
    (hpaths : ∀ᵐ ω ∂P,
      AEStronglyMeasurable (fun r => m r (X ω r)) ((volume : Measure ℝ).restrict (Icc 0 1)) ∧
      (∀ᵐ r ∂((volume : Measure ℝ).restrict (Icc 0 1)), |m r (X ω r)|≤1) ∧
      ContinuousOn (W ω) (Icc 0 1) ∧
      ∀ r ∈ Ico (0:ℝ) 1, X ω r = W ω r + ∫ v in (0:ℝ)..r, γ v * m v (X ω v))
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 (1:ℝ))) (htI : ∀ n, t n ∈ Ico (0:ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X ω (t n)) atTop
      (𝓝 (W ω 1 + ∫ v in (0:ℝ)..1, γ v * m v (X ω v))) := by
  have htW : Tendsto t atTop (𝓝[Ico (0:ℝ) 1] (1:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨ht,Filter.Eventually.of_forall htI⟩
  filter_upwards [hpaths] with ω h
  exact (actual_cavity_path_integrable_drift_terminal γ m (X ω) (W ω) hγ h.1 h.2.1 h.2.2.1 h.2.2.2).comp htW

#print axioms actual_cavity_path_integrable_drift_terminal
#print axioms actual_cavity_diffusion_ae_terminal

end
end SKPankov
