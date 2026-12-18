import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
theorem local_min_second_jet_nonneg {f : ℝ → ℝ} {x : ℝ}
    (hmin : ∀ᶠ z in 𝓝 x, f x ≤ f z)
    (hdf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    (hd₂ : DifferentiableAt ℝ (deriv f) x) :
    0 ≤ deriv (deriv f) x := by
  have hfx : deriv f x = 0 := (show IsLocalMin f x from hmin).deriv_eq_zero
  by_contra! H
  have hlim := hd₂.hasDerivAt.tendsto_slope_zero_right
  have hneg := hlim.eventually (gt_mem_nhds H)
  have hr : ∀ᶠ s in 𝓝[>] (0:ℝ), deriv f (x+s) < 0 := by
    filter_upwards [hneg,self_mem_nhdsWithin] with s hs hp
    have hp' : 0 < s := hp
    have hs' : s⁻¹ * deriv f (x+s) < 0 := by simpa [hfx] using hs
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr hp').le hn)) hs'
  obtain ⟨ε,hε,hinside⟩ := (nhdsGT_basis 0).eventually_iff.1 hr
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 (hmin.and hdf)
  let b := x + min ε δ / 2
  have hd : 0 < min ε δ / 2 := half_pos (lt_min hε hδ)
  have hbd : b-x < δ := by
    dsimp [b]
    nlinarith [half_lt_self (lt_min hε hδ),min_le_right ε δ]
  have hbe : b-x < ε := by
    dsimp [b]
    nlinarith [half_lt_self (lt_min hε hδ),min_le_left ε δ]
  have hxb : x < b := by dsimp [b]; linarith
  have hbag (z) (hz : z ∈ Icc x b) : z ∈ Metric.ball x δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
    linarith [hz.2]
  obtain ⟨c,hc,hC⟩ := exists_deriv_eq_slope f hxb
    (fun z hz => (hball (hbag z hz)).2.continuousAt.continuousWithinAt)
    (fun z hz => (hball (hbag z (Ioo_subset_Icc_self hz))).2.differentiableWithinAt)
  have hci : c-x ∈ Ioo 0 ε := ⟨sub_pos.mpr hc.1,by linarith [hc.2]⟩
  have hder : deriv f c < 0 := by simpa using hinside hci
  have hend : f x ≤ f b := (hball (hbag b ⟨hxb.le,le_rfl⟩)).1
  rw [hC] at hder
  exact not_lt_of_ge (div_nonneg (sub_nonneg.mpr hend) (sub_nonneg.mpr hxb.le)) hder
end TruncatedCircumradius
