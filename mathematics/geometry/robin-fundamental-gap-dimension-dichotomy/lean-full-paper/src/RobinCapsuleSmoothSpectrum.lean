import RobinCapsuleSmoothRegion
import RobinScalePhysicalEigenvalue
import RobinSolidShapeContinuity
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open RobinCapsule RobinSmoothing
set_option maxHeartbeats 2400000
def capSmoothDiam (d:ℕ) (D ε:ℝ) (hε:0<ε) (hD:ε<D/2) (n:ℕ):ℝ :=
  diam (capRawSmoothRegion d D ε hε hD n).carrier
theorem cap_smooth_diam_pos (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (n:ℕ):
    0<capSmoothDiam d D ε hε hD n :=
  (mul_pos (shrink_range n).1 (by linarith)).trans_le (cap_raw_smooth_diam_bounds d hε hD n).1
theorem cap_smooth_diam_limit (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2):
    Tendsto (capSmoothDiam d D ε hε hD) atTop (𝓝 D) := by
  have H:Tendsto (fun n=>shrink n*D) atTop (𝓝 D):=by simpa using shrink_tendsto.mul_const D
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le H tendsto_const_nhds
    (fun n=>(cap_raw_smooth_diam_bounds d hε hD n).1) (fun n=>(cap_raw_smooth_diam_bounds d hε hD n).2)
def capSmoothScale (d:ℕ) (D ε:ℝ) (hε:0<ε) (hD:ε<D/2) (n:ℕ):CenteredRegion (d+2):=
  scaledCentered (capRawSmoothCentered d D ε hε hD n) (D/capSmoothDiam d D ε hε hD n)
    (div_pos (by linarith) (cap_smooth_diam_pos d hε hD n))
theorem cap_smooth_exact_diameter (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (n:ℕ):
    diam (capSmoothScale d D ε hε hD n).region.carrier=D := by
  unfold capSmoothScale scaledCentered
  rw [scaled_actual_diam]
  change D/capSmoothDiam d D ε hε hD n * capSmoothDiam d D ε hε hD n=D
  exact div_mul_cancel₀ _ (cap_smooth_diam_pos d hε hD n).ne'
theorem cap_smooth_raw_spectrum (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2)
    {β:ℕ→ℝ} {b:ℝ} (hβ:Tendsto β atTop (𝓝 b)) (hβ0:∀ n,0≤β n) (hb:0≤b) (j:ℕ):
    Tendsto (fun n=>robinEigenvalue (capRawSmoothCentered d D ε hε hD n) (β n) j) atTop
      (𝓝 (robinEigenvalue (capsuleActualCentered d D ε hε hD) b j)) := by
  obtain ⟨hrK,hrn⟩:=cap_raw_smooth_common_ball d hε hD
  let A:=capsuleActualRegion d D ε hε hD
  exact robin_solid_shape_eigenvalue_continuity A (capRawSmoothRegion d D ε hε hD) A
    (fun n=>(cap_smooth_sandwich d hε hD n).2) (Subset.rfl) (by linarith:0<ε/2) (by linarith:0≤D) hrn hrK
    (fun n z hz=>by simp only [sub_zero]; exact cap_norm_bound d hε hD ((cap_smooth_sandwich d hε hD n).2 hz))
    (fun z hz=>by simp only [sub_zero]; exact cap_norm_bound d hε hD hz)
    (cap_raw_smooth_hausdorff d hε hD) hβ hβ0 hb j
theorem cap_smooth_scaled_spectrum (d:ℕ) {D ε β:ℝ} (hε:0<ε) (hD:ε<D/2) (hβ:0≤β) (j:ℕ):
    Tendsto (fun n=>robinEigenvalue (capSmoothScale d D ε hε hD n) β j) atTop
      (𝓝 (robinEigenvalue (capsuleActualCentered d D ε hε hD) β j)) := by
  have hD0:0<D:=by linarith
  let s:=fun n=>D/capSmoothDiam d D ε hε hD n
  have hs n:0<s n:=div_pos hD0 (cap_smooth_diam_pos d hε hD n)
  have hS:Tendsto s atTop (𝓝 1):=by simpa [s,hD0.ne'] using (tendsto_const_nhds (x:=D)).div (cap_smooth_diam_limit d hε hD) hD0.ne'
  have hB:=cap_smooth_raw_spectrum d hε hD (by simpa using hS.mul_const β: Tendsto (fun n=>s n*β) atTop (𝓝 β))
    (fun n=>mul_nonneg (hs n).le hβ) hβ j
  have HT:=((hS.inv₀ one_ne_zero).pow 2).mul hB
  have HT':Tendsto (fun n=>(s n)⁻¹^2*robinEigenvalue (capRawSmoothCentered d D ε hε hD n) (s n*β) j) atTop
    (𝓝 (robinEigenvalue (capsuleActualCentered d D ε hε hD) β j)):=by simpa using HT
  apply HT'.congr'
  exact Eventually.of_forall fun n=>(robin_eigenvalue_scale (capRawSmoothCentered d D ε hε hD n) (s n) (hs n) (by omega) hβ j).symm
#print axioms cap_smooth_diam_limit
#print axioms cap_smooth_exact_diameter
#print axioms cap_smooth_raw_spectrum
#print axioms cap_smooth_scaled_spectrum
end RobinFull
