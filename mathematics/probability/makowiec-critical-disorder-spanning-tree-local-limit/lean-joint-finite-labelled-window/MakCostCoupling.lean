import MakUniformPrior
import MakPathVisible
import MakCutoffCoefficients

open Filter
open scoped Topology
namespace MakWindow

theorem exponential_uniform_gap_bound {n x : ℝ} (hn : 0<n) (hx : 0≤x) (hx' : x≤n) :
    |exponentialToUniform n x-x| ≤ x^2/n := by
  have hxx : |-x/n|≤1 := by
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hn.le), neg_div,neg_neg]
    exact (div_le_iff₀ hn).mpr (by simpa using hx')
  have h := Real.abs_exp_sub_one_sub_id_le hxx
  have he : exponentialToUniform n x-x = -n*(Real.exp (-x/n)-1-(-x/n)) := by
    unfold exponentialToUniform
    field_simp
    ring
  rw [he, abs_mul, abs_neg, abs_of_pos hn]
  calc
    _ ≤ n*(x/n)^2 := by
      simpa [neg_div] using mul_le_mul_of_nonneg_left h hn.le
    _ = _ := by field_simp

/-- The independently exponential unmarked PWIT coupling can therefore be
transported to the paper's exact scaled-uniform costs at every observed
finite label coordinate, with no changed cost-window threshold at a
boundary-free limiting realization. -/
theorem cost_transform_tendsto {x : ℕ→ℝ} {x₀ : ℝ}
    (h : Tendsto x atTop (𝓝 x₀)) (hnn : ∀ᶠ n in atTop, 0≤x n) :
    Tendsto (fun n : ℕ => exponentialToUniform ((n:ℝ)+1) (x n)) atTop (𝓝 x₀) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hBound := h.eventually (gt_mem_nhds (show x₀<x₀+1 by linarith))
  have hBig := hN.eventually (eventually_ge_atTop (x₀+1))
  have hQ : Tendsto (fun n => (x n)^2/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (h.pow 2).mul hN.inv_tendsto_atTop
  have hh : Tendsto (fun n : ℕ => exponentialToUniform ((n:ℝ)+1) (x n)-x n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hQ
    filter_upwards [hnn,hBound,hBig] with n hn h₁ h₂
    rw [Real.norm_eq_abs]
    exact exponential_uniform_gap_bound (by positivity) hn (h₁.le.trans h₂)
  convert hh.add h using 1
  · ext n; ring
  · simp

theorem cost_cut_eventually_eq {x : ℕ→ℝ} {x₀ S : ℝ}
    (h : Tendsto x atTop (𝓝 x₀)) (hNoBoundary : x₀≠S) :
    ∀ᶠ n in atTop, (x n≤S ↔ x₀≤S) := by
  rcases lt_or_gt_of_ne hNoBoundary with hLt|hGt
  · filter_upwards [h.eventually (gt_mem_nhds hLt)] with n hn
    exact iff_of_true hn.le hLt.le
  · filter_upwards [h.eventually (lt_mem_nhds hGt)] with n hn
    exact iff_of_false (not_le.mpr hn) (not_le.mpr hGt)
end MakWindow
