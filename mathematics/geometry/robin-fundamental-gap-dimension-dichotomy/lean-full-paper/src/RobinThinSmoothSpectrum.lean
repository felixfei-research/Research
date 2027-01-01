import RobinThinSmoothConvergence
import RobinScalePhysicalEigenvalue
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open RobinThin RobinSmoothing
set_option maxHeartbeats 850000
def thinRawSmoothCentered (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) (n : ℕ) : CenteredRegion (k+3) :=
  ⟨thinRawSmoothRegion k D ε hD hε n,0,thin_raw_smooth_origin k hD hε n⟩
def thinRawScale (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) : CenteredRegion (k+3) :=
  scaledCentered (thinPhysicalCentered k D ε hD hε) (D/thinRawDiameter k D ε)
    (div_pos hD (hD.trans_le (thinRawDiameter_bounds k hD hε).1))
def thinSmoothScale (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) (n : ℕ) : CenteredRegion (k+3) :=
  scaledCentered (thinRawSmoothCentered k D ε hD hε n) (D/smoothedDiameter k D ε n)
    (div_pos hD (smoothed_diameter_positive k hD hε n))
theorem thin_smooth_raw_spectrum (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {β : ℕ→ℝ} {b : ℝ} (hβ : Tendsto β atTop (𝓝 b)) (hβ0 : ∀ n,0≤β n) (hb : 0≤b) (j : ℕ) :
    Tendsto (fun n=>robinEigenvalue (thinRawSmoothCentered k D ε hD hε n) (β n) j) atTop
      (𝓝 (robinEigenvalue (thinPhysicalCentered k D ε hD hε) b j)) := by
  obtain ⟨r,hr,hrK,hrn⟩:=thin_raw_smooth_common_ball k hD hε
  let A:=thinPhysicalRegion k D ε hD hε
  let R:=D+(k+3)*ε
  have hR : 0≤R:=by dsimp [R]; positivity
  have H:=robin_solid_shape_eigenvalue_continuity A (thinRawSmoothRegion k D ε hD hε) A
    (thin_raw_smooth_subset k hD hε) (Subset.rfl) hr hR hrn hrK
    (fun n z hz=>by simp only [sub_zero]; exact thin_physical_bound k hD hε z (thin_raw_smooth_subset k hD hε n hz))
    (fun z hz=>by simp only [sub_zero]; exact thin_physical_bound k hD hε z hz)
    (thin_raw_smooth_hausdorff k hD hε) hβ hβ0 hb j
  exact H
theorem thin_smooth_scaled_spectrum (k : ℕ) {D ε β : ℝ} (hD : 0<D) (hε : 0<ε) (hβ : 0≤β) (j : ℕ) :
    Tendsto (fun n=>robinEigenvalue (thinSmoothScale k D ε hD hε n) β j) atTop
      (𝓝 (robinEigenvalue (thinRawScale k D ε hD hε) β j)) := by
  let s:=fun n=>D/smoothedDiameter k D ε n
  let s₀:=D/thinRawDiameter k D ε
  have hs₀ : 0<s₀:=div_pos hD (hD.trans_le (thinRawDiameter_bounds k hD hε).1)
  have hs n : 0<s n:=div_pos hD (smoothed_diameter_positive k hD hε n)
  have hS : Tendsto s atTop (𝓝 s₀):=normalization_factor_limit k hD hε
  have hB:=thin_smooth_raw_spectrum k hD hε (hS.mul_const β)
    (fun n=>mul_nonneg (hs n).le hβ) (mul_nonneg hs₀.le hβ) j
  have hfactor:= (hS.inv₀ hs₀.ne').pow 2
  have HT:=hfactor.mul hB
  convert HT using 1
  · ext n
    exact robin_eigenvalue_scale (thinRawSmoothCentered k D ε hD hε n) (s n) (hs n) (by omega) hβ j
  · congr 1
    exact robin_eigenvalue_scale (thinPhysicalCentered k D ε hD hε) s₀ hs₀ (by omega) hβ j
#print axioms thin_smooth_raw_spectrum
#print axioms thin_smooth_scaled_spectrum
end RobinFull
