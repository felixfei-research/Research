import QuantumDotWeightLimit
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
open Filter Topology Set MeasureTheory Metric
namespace QuantumDotC2

def closedDisk : Set ℂ := Metric.closedBall 0 1

noncomputable def contractionWeight (D : ℂ→ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  r*‖D ((r:ℂ)*z)‖

theorem closedDisk_stability {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {z : ℂ} (hz : z ∈ closedDisk) : (r:ℂ)*z ∈ closedDisk := by
  simp only [closedDisk,Metric.mem_closedBall,dist_zero_right] at hz ⊢
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left hz hr).trans (by simpa using hr')

theorem conformal_norm_extrema (D : ℂ→ℂ) (hD : ContinuousOn D closedDisk)
    (hn : ∀ z ∈ closedDisk, D z ≠ 0) :
    ∃ l > 0, ∃ M ≥ 0, ∀ z ∈ closedDisk, l ≤ ‖D z‖ ∧ ‖D z‖ ≤ M := by
  have hc : IsCompact closedDisk := isCompact_closedBall _ _
  have hh : closedDisk.Nonempty := ⟨0,by simp [closedDisk,Metric.mem_closedBall]⟩
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hh hD.norm
  obtain ⟨y,hy,hM⟩ := hc.exists_isMaxOn hh hD.norm
  exact ⟨‖D z‖,norm_pos_iff.mpr (hn z hz),‖D y‖,norm_nonneg _,
    fun a ha => ⟨hm ha,hM ha⟩⟩

theorem conformal_weight_uniform (D : ℂ→ℂ) (hD : ContinuousOn D closedDisk)
    (l : Filter ℕ) (r : ℕ → ℝ) (hr : Tendsto r l (𝓝 1))
    (hrI : ∀ᶠ n in l, 0 ≤ r n ∧ r n ≤ 1) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ z ∈ closedDisk, |contractionWeight D (r n) z - ‖D z‖| ≤ ε := by
  have hc : IsCompact closedDisk := isCompact_closedBall _ _
  have hh : closedDisk.Nonempty := ⟨0,by simp [closedDisk,Metric.mem_closedBall]⟩
  obtain ⟨y,_,hM⟩ := hc.exists_isMaxOn hh hD.norm
  let M := ‖D y‖+1
  have hM₀ : 0 < M := by dsimp [M]; positivity
  intro ε hε
  obtain ⟨δ,hδ,huc⟩ := (Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hD)) (ε/2) (by positivity)
  have hsmall := (Metric.tendsto_nhds.1 hr) (min δ (ε/(2*M))) (lt_min hδ (by positivity))
  filter_upwards [hrI,hsmall] with n hn hnn
  intro z hz
  rw [Real.dist_eq] at hnn
  have hd : dist ((r n:ℂ)*z) z ≤ |r n-1| := by
    have he : (r n:ℂ)*z-z = ((r n:ℂ)-1)*z := by ring
    rw [dist_eq_norm,he,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real]
    have hz' : ‖z‖ ≤ 1 := by simpa [closedDisk,Metric.mem_closedBall,dist_zero_right] using hz
    exact mul_le_of_le_one_right (abs_nonneg _) hz'
  have hDx := huc ((r n:ℂ)*z) (closedDisk_stability hn.1 hn.2 hz) z hz
    (hd.trans_lt (lt_of_lt_of_le hnn (min_le_left _ _)))
  have hdiff := (abs_norm_sub_norm_le (D ((r n:ℂ)*z)) (D z)).trans_lt
    (by simpa [dist_eq_norm] using hDx)
  have hweight : contractionWeight D (r n) z - ‖D z‖ =
      r n*(‖D ((r n:ℂ)*z)‖-‖D z‖)+(r n-1)*‖D z‖ := by unfold contractionWeight; ring
  rw [hweight]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hn.1,abs_of_nonneg (norm_nonneg (D z))]
  have h₁ := (mul_le_mul_of_nonneg_left hdiff.le hn.1).trans
    (by simpa using mul_le_mul_of_nonneg_right hn.2 (show 0 ≤ ε/2 by positivity))
  have hnorm : ‖D z‖ ≤ M := (hM hz).trans (by dsimp [M]; linarith)
  have h₂ := (mul_le_mul_of_nonneg_left hnorm (abs_nonneg (r n-1))).trans
    (mul_le_mul_of_nonneg_right (lt_of_lt_of_le hnn (min_le_right _ _)).le hM₀.le)
  have heq : ε/(2*M)*M = ε/2 := by field_simp
  rw [heq] at h₂
  linarith

theorem conformal_weight_multiplicative (D : ℂ→ℂ) (hD : ContinuousOn D closedDisk)
    (hn : ∀ z ∈ closedDisk, D z ≠ 0)
    (l : Filter ℕ) (r : ℕ→ℝ) (hr : Tendsto r l (𝓝 1))
    (hrI : ∀ᶠ n in l, 0 ≤ r n ∧ r n ≤ 1) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ z ∈ closedDisk,
      (1-ε)*‖D z‖ ≤ contractionWeight D (r n) z ∧
        contractionWeight D (r n) z ≤ (1+ε)*‖D z‖ := by
  obtain ⟨m,hm,M,hM,hD'⟩ := conformal_norm_extrema D hD hn
  intro ε hε
  exact (conformal_weight_uniform D hD l r hr hrI (ε*m) (by positivity)).mono (fun n h z hz => by
    have hb := (abs_le.mp (h z hz))
    have hc := mul_le_mul_of_nonneg_left (hD' z hz).1 hε.le
    constructor <;> nlinarith only [hb.1,hb.2,hc])

end QuantumDotC2
