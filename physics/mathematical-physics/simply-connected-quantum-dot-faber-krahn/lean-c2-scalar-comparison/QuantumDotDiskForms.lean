import QuantumDotConformalWeights
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Real.Sqrt
open Filter Topology Set MeasureTheory Metric
namespace QuantumDotC2

variable {U : Type*} (C : DiskCoordinates U ℂ ℂ)

noncomputable def conformalWeights (D : ℂ→ℂ) (hDm : Measurable D)
    {r m M : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hm : 0 < m)
    (hD : ∀ z ∈ closedDisk, m ≤ ‖D z‖ ∧ ‖D z‖ ≤ M)
    (hVol : ∀ᵐ z ∂C.volume, z ∈ closedDisk)
    (hBd : ∀ᵐ z ∂C.boundary, z ∈ closedDisk) :
    PositiveWeights C where
  volumeFactor := contractionWeight D r
  boundaryFactor := contractionWeight D r
  vmeas := ((hDm.comp (measurable_const.mul measurable_id)).norm.const_mul r).aestronglyMeasurable
  bmeas := ((hDm.comp (measurable_const.mul measurable_id)).norm.const_mul r).aestronglyMeasurable
  lower := r*m
  upper := r*M
  lower_pos := mul_pos hr hm
  bounds_v := hVol.mono fun z hz => by
    have h := hD _ (closedDisk_stability hr.le hr' hz)
    exact ⟨mul_le_mul_of_nonneg_left h.1 hr.le,mul_le_mul_of_nonneg_left h.2 hr.le⟩
  bounds_b := hBd.mono fun z hz => by
    have h := hD _ (closedDisk_stability hr.le hr' hz)
    exact ⟨mul_le_mul_of_nonneg_left h.1 hr.le,mul_le_mul_of_nonneg_left h.2 hr.le⟩

noncomputable def diskScaleWeights (R : ℝ) (hR : 0 < R) : PositiveWeights C where
  volumeFactor := fun _ => R
  boundaryFactor := fun _ => R
  vmeas := aestronglyMeasurable_const
  bmeas := aestronglyMeasurable_const
  lower := R
  upper := R
  lower_pos := hR
  bounds_v := Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩
  bounds_b := Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩

theorem conformal_weight_close_on_disk (D : ℂ→ℂ) (hD : ContinuousOn D closedDisk)
    (hD0 : ∀ z ∈ closedDisk, D z ≠ 0) (hDm : Measurable D)
    {m M : ℝ} (hm : 0 < m) (hB : ∀ z ∈ closedDisk, m ≤ ‖D z‖ ∧ ‖D z‖ ≤ M)
    (hVol : ∀ᵐ z ∂C.volume, z ∈ closedDisk)
    (hBd : ∀ᵐ z ∂C.boundary, z ∈ closedDisk)
    (l : Filter ℕ) (r : ℕ → ℝ) (hr : Tendsto r l (𝓝 1))
    (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n ≤ 1) :
    ∀ ε > 0, ∀ᶠ n in l, multiplicativeClose C
      (conformalWeights C D hDm (hr0 n) (hr1 n) hm hB hVol hBd)
      (conformalWeights C D hDm zero_lt_one le_rfl hm hB hVol hBd) ε := by
  intro ε hε
  refine (conformal_weight_multiplicative D hD hD0 l r hr
    (Eventually.of_forall fun n => ⟨(hr0 n).le,hr1 n⟩) ε hε).mono ?_
  intro n hn
  exact ⟨hVol.mono fun z hz => by simpa [conformalWeights,contractionWeight] using hn z hz,
    hBd.mono fun z hz => by simpa [conformalWeights,contractionWeight] using hn z hz⟩

noncomputable def conformalArea (D : ℂ→ℂ) (r : ℝ) := ∫ z, (contractionWeight D r z)^2 ∂C.volume

noncomputable def matchedRadius (D : ℂ→ℂ) (r : ℝ) := Real.sqrt (conformalArea C D r/Real.pi)

theorem conformal_area_pos [IsFiniteMeasure C.volume]
    (hμ : 0 < C.volume.real Set.univ)
    (D : ℂ→ℂ) (hDm : Measurable D) {r m M : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hm : 0 < m) (hB : ∀ z ∈ closedDisk, m ≤ ‖D z‖ ∧ ‖D z‖ ≤ M)
    (hVol : ∀ᵐ z ∂C.volume, z ∈ closedDisk) :
    0 < conformalArea C D r := by
  have hV := integrable_const (μ := C.volume) ((r*M)^2)
  have hInt : Integrable (fun z => (contractionWeight D r z)^2) C.volume := by
    refine hV.mono' (((hDm.comp (measurable_const.mul measurable_id)).norm.const_mul r).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hVol] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hZ := hB _ (closedDisk_stability hr0.le hr1 hz)
    exact pow_le_pow_left₀ (mul_nonneg hr0.le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hZ.2 hr0.le) _
  have hh : (∫ _ : ℂ,(r*m)^2 ∂C.volume) ≤ conformalArea C D r := by
    unfold conformalArea
    refine integral_mono_ae (integrable_const _) hInt ?_
    filter_upwards [hVol] with z hz
    exact pow_le_pow_left₀ (mul_nonneg hr0.le hm.le)
      (mul_le_mul_of_nonneg_left (hB _ (closedDisk_stability hr0.le hr1 hz)).1 hr0.le) _
  rw [integral_const,smul_eq_mul] at hh
  exact (mul_pos hμ (sq_pos_of_pos (mul_pos hr0 hm))).trans_le hh

theorem conformal_area_tendsto [IsFiniteMeasure C.volume]
    (D : ℂ→ℂ) (hD : ContinuousOn D closedDisk) (hDm : Measurable D)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ z ∈ closedDisk, ‖D z‖ ≤ M)
    (hVol : ∀ᵐ z ∂C.volume, z ∈ closedDisk)
    (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝 1))
    (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n ≤ 1) :
    Tendsto (fun n => conformalArea C D (r n)) atTop (𝓝 (conformalArea C D 1)) := by
  apply tendsto_integral_of_dominated_convergence (bound := fun _ => M^2)
  · intro n
    exact (((hDm.comp (measurable_const.mul measurable_id)).norm.const_mul (r n)).pow_const 2).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [hVol] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hZ := hB _ (closedDisk_stability (hr0 n).le (hr1 n) hz)
    have hL : contractionWeight D (r n) z ≤ M :=
      (mul_le_mul_of_nonneg_left hZ (hr0 n).le).trans (by simpa using (
        mul_le_mul_of_nonneg_right (hr1 n) hM))
    exact pow_le_pow_left₀ (mul_nonneg (hr0 n).le (norm_nonneg _)) hL _
  · filter_upwards [hVol] with z hz
    have hpt : Tendsto (fun n => contractionWeight D (r n) z) atTop (𝓝 ‖D z‖) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      exact (conformal_weight_uniform D hD atTop r hr
        (Eventually.of_forall fun n => ⟨(hr0 n).le,hr1 n⟩) (ε/2) (by positivity)).mono
        (fun n hn => by rw [Real.dist_eq]; linarith [hn z hz])
    simpa [contractionWeight] using hpt.pow 2

theorem matched_radius_tendsto [IsFiniteMeasure C.volume]
    (D : ℂ→ℂ) (hD : ContinuousOn D closedDisk) (hDm : Measurable D)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ z ∈ closedDisk, ‖D z‖ ≤ M)
    (hVol : ∀ᵐ z ∂C.volume, z ∈ closedDisk)
    (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝 1))
    (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n ≤ 1) :
    Tendsto (fun n => matchedRadius C D (r n)) atTop (𝓝 (matchedRadius C D 1)) :=
  Real.continuous_sqrt.continuousAt.tendsto.comp
    ((conformal_area_tendsto C D hD hDm hM hB hVol r hr hr0 hr1).div_const Real.pi)

end QuantumDotC2
