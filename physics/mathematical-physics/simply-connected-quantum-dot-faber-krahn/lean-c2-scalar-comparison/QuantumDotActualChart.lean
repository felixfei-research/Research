import QuantumDotPhysicalC2
import Mathlib.Analysis.Calculus.Deriv.Mul
open Filter Topology Set MeasureTheory Metric
namespace QuantumDotC2

def openDisk : Set ℂ := Metric.ball 0 1

structure ConformalChart where
  F : ℂ → ℂ
  D : ℂ → ℂ
  interiorDerivative : ∀ z ∈ openDisk, HasDerivAt F (D z) z
  extensionContinuous : ContinuousOn D closedDisk
  extensionMeasurable : Measurable D
  derivativeNonzero : ∀ z ∈ closedDisk, D z ≠ 0
  injectiveOnClosure : Set.InjOn F closedDisk

theorem actual_chart_dilation_derivative (H : ConformalChart) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ closedDisk) :
    HasDerivAt (fun w => H.F ((r:ℂ)*w)) ((r:ℂ)*H.D ((r:ℂ)*z)) z ∧
    ‖(r:ℂ)*H.D ((r:ℂ)*z)‖ = contractionWeight H.D r z := by
  have hzn : ‖z‖ ≤ 1 := by simpa [closedDisk,Metric.mem_closedBall,dist_zero_right] using hz
  have hmem : (r:ℂ)*z ∈ openDisk := by
    rw [openDisk,Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le hzn).trans_lt hr1
  have h := (H.interiorDerivative _ hmem).comp z ((hasDerivAt_id z).const_mul (r:ℂ))
  constructor
  · simpa [mul_comm,Function.comp_def] using h
  · simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0.le,contractionWeight]

theorem actual_chart_dilation_injective (H : ConformalChart) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Set.InjOn (fun w => H.F ((r:ℂ)*w)) closedDisk := by
  intro x hx y hy h
  exact mul_left_cancel₀ (show (r:ℂ) ≠ 0 from by exact_mod_cast hr0.ne')
    (H.injectiveOnClosure (closedDisk_stability hr0.le hr1 hx)
      (closedDisk_stability hr0.le hr1 hy) h)
end QuantumDotC2

namespace QuantumDotC2
open Filter Topology Set MeasureTheory Metric

noncomputable def exhaustionRadius (n : ℕ) : ℝ := 1-((n:ℝ)+2)⁻¹

theorem exhaustionRadius_range (n : ℕ) : 0 < exhaustionRadius n ∧ exhaustionRadius n < 1 := by
  have h : 0 < (n:ℝ)+2 := by positivity
  have h₂ : ((n:ℝ)+2)⁻¹ < 1 := (inv_lt_one₀ h).2 (by linarith)
  have h₀ : 0 < ((n:ℝ)+2)⁻¹ := inv_pos.mpr h
  exact ⟨by dsimp [exhaustionRadius]; linarith, by dsimp [exhaustionRadius]; linarith⟩

theorem exhaustionRadius_convergence : Tendsto exhaustionRadius atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (show ∀ n : ℕ, (n:ℝ) ≤ (n:ℝ)+2 from fun _ => by linarith)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [exhaustionRadius] using (tendsto_const_nhds (x := (1:ℝ))).sub h.inv_tendsto_atTop

theorem conformal_exhaustion_c2_scalar_inequality {U : Type*} [Nonempty U]
    (T : PhysicalDiskTrials U) [IsFiniteMeasure T.coordinates.volume]
    (hμ : 0 < T.coordinates.volume.real Set.univ) (H : ConformalChart)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hB : ∀ z ∈ closedDisk, m ≤ ‖H.D z‖ ∧ ‖H.D z‖ ≤ M)
    (hVol : ∀ᵐ z ∂T.coordinates.volume, z ∈ closedDisk)
    (hBd : ∀ᵐ z ∂T.coordinates.boundary, z ∈ closedDisk)
    {a : ℝ} (ha : 0 < a) (scalar disk : ℕ → ℝ) (scalarLimit diskLimit : ℝ)
    (onExhaustion : ∀ n, ActualChartSpectrum T
      (conformalWeights T.coordinates H.D H.extensionMeasurable (exhaustionRadius_range n).1
        (exhaustionRadius_range n).2.le hm hB hVol hBd) a (scalar n))
    (onLimit : ActualChartSpectrum T
      (conformalWeights T.coordinates H.D H.extensionMeasurable zero_lt_one le_rfl hm hB hVol hBd)
        a scalarLimit)
    (onDisk : ∀ n, ActualChartSpectrum T
      (diskScaleWeights T.coordinates (matchedRadius T.coordinates H.D (exhaustionRadius n))
        (matched_radius_positive T.coordinates hμ H.D H.extensionMeasurable
          (exhaustionRadius_range n).1 (exhaustionRadius_range n).2.le hm hB hVol)) a (disk n))
    (onMatchedDisk : ActualChartSpectrum T
      (diskScaleWeights T.coordinates (matchedRadius T.coordinates H.D 1)
        (matched_radius_positive T.coordinates hμ H.D H.extensionMeasurable zero_lt_one le_rfl hm hB hVol))
        a diskLimit)
    (smoothComparison : ∀ n, disk n ≤ scalar n) :
    (∀ n, Set.InjOn (fun z => H.F ((exhaustionRadius n:ℂ)*z)) closedDisk ∧
      ∀ z ∈ closedDisk,
        HasDerivAt (fun u => H.F ((exhaustionRadius n:ℂ)*u))
          ((exhaustionRadius n:ℂ)*H.D ((exhaustionRadius n:ℂ)*z)) z ∧
        ‖(exhaustionRadius n:ℂ)*H.D ((exhaustionRadius n:ℂ)*z)‖ =
          contractionWeight H.D (exhaustionRadius n) z) ∧
    Tendsto scalar atTop (𝓝 scalarLimit) ∧ Tendsto disk atTop (𝓝 diskLimit) ∧
      diskLimit ≤ scalarLimit := by
  refine ⟨fun n => ⟨actual_chart_dilation_injective H (exhaustionRadius_range n).1
      (exhaustionRadius_range n).2.le,fun z hz =>
        actual_chart_dilation_derivative H (exhaustionRadius_range n).1 (exhaustionRadius_range n).2 hz⟩,
    actual_c2_scalar_faber_krahn T hμ H.D H.extensionContinuous H.extensionMeasurable hm hM hB
      hVol hBd exhaustionRadius exhaustionRadius_convergence (fun n => (exhaustionRadius_range n).1)
      (fun n => (exhaustionRadius_range n).2.le) ha scalar disk scalarLimit diskLimit
      onExhaustion onLimit onDisk onMatchedDisk smoothComparison⟩

end QuantumDotC2
