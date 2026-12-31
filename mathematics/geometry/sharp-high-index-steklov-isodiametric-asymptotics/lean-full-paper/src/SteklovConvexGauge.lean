import Mathlib.Analysis.Convex.Gauge
import Mathlib.Tactic

noncomputable section
open Set Metric
open scoped NNReal Pointwise Topology
namespace SharpSteklov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def steklovCentered (K : Set E) (c : E) : Set E := (-c) +ᵥ K

def steklovGauge (K : Set E) (c : E) : E → ℝ := gauge (steklovCentered K c)

theorem steklov_centered_convex {K : Set E} (hK : Convex ℝ K) (c : E) :
    Convex ℝ (steklovCentered K c) := hK.vadd (-c)

theorem steklov_centered_nhds {K : Set E} {c : E}
    (hc : c ∈ interior K) : steklovCentered K c ∈ 𝓝 0 := by
  rw [← mem_interior_iff_mem_nhds, steklovCentered, interior_vadd]
  exact (mem_vadd_set_iff_neg_vadd_mem).2 (by simpa using hc)

theorem steklov_centered_compact {K : Set E} (hK : IsCompact K) (c : E) :
    IsCompact (steklovCentered K c) := by
  unfold steklovCentered
  rw [← image_vadd]
  exact hK.image (continuous_const.add continuous_id)

theorem steklov_gauge_pos {K : Set E} (hK : IsCompact K) {c z : E}
    (hc : c ∈ interior K) (hz : z ≠ 0) :
    0 < steklovGauge K c z := by
  exact (gauge_pos (absorbent_nhds_zero (steklov_centered_nhds hc))
    (NormedSpace.isVonNBounded_of_isBounded ℝ (steklov_centered_compact hK c).isBounded)).2 hz

theorem steklov_gauge_lipschitz {K : Set E} (hK : Convex ℝ K) {c : E}
    (hc : c ∈ interior K) :
    ∃ C : ℝ≥0, LipschitzWith C (steklovGauge K c) :=
  (steklov_centered_convex hK c).lipschitz_gauge (steklov_centered_nhds hc)

theorem steklov_gauge_interior {K : Set E} (hK : Convex ℝ K) {c z : E}
    (hc : c ∈ interior K) :
    steklovGauge K c z < 1 ↔ c+z ∈ interior K := by
  rw [steklovGauge,gauge_lt_one_iff_mem_interior (steklov_centered_convex hK c)
    (steklov_centered_nhds hc),steklovCentered,interior_vadd,mem_vadd_set_iff_neg_vadd_mem]
  simp

theorem steklov_gauge_frontier {K : Set E} (hK : Convex ℝ K) {c z : E}
    (hc : c ∈ interior K) :
    steklovGauge K c z = 1 ↔ c+z ∈ frontier K := by
  rw [steklovGauge,gauge_eq_one_iff_mem_frontier (steklov_centered_convex hK c)
    (steklov_centered_nhds hc),steklovCentered,← closure_diff_interior,closure_vadd,interior_vadd]
  simp only [mem_diff,mem_vadd_set_iff_neg_vadd_mem]
  simp [← closure_diff_interior]

theorem steklov_gauge_radial_mem {K : Set E} (hK : Convex ℝ K) (hC : IsCompact K) {c z : E}
    (hc : c ∈ interior K) (hz : z ≠ 0) :
    c+(steklovGauge K c z)⁻¹ • z ∈ frontier K := by
  have hp := steklov_gauge_pos hC hc hz
  apply (steklov_gauge_frontier hK hc).1
  unfold steklovGauge at *
  rw [gauge_smul_of_nonneg (inv_nonneg.mpr hp.le),smul_eq_mul,inv_mul_cancel₀ hp.ne']

#print axioms steklov_gauge_pos
#print axioms steklov_gauge_lipschitz
#print axioms steklov_gauge_interior
#print axioms steklov_gauge_frontier
#print axioms steklov_gauge_radial_mem
end SharpSteklov
