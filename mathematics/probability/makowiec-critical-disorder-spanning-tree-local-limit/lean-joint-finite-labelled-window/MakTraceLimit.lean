import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open Filter
namespace MakWindow

/-- The epsilon-root trace transfer after bounded-degree/cost truncation.
Only the *truncated* root diagonal expectations are required to converge;
the full assertion is reconstructed from two independent deletion bounds. -/
theorem tendsto_of_two_deletion_errors
    (f : ℕ → ℝ) (g : ℝ)
    (truncated : ℕ → ℕ → ℝ) (limTruncated : ℕ → ℝ)
    (hlocal : ∀ m, Tendsto (truncated m) atTop (nhds (limTruncated m)))
    (hdelete : ∀ δ > (0:ℝ), ∃ m,
       |limTruncated m-g| ≤ δ ∧ ∀ᶠ n in atTop, |f n-truncated m n| ≤ δ) :
    Tendsto f atTop (nhds g) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm,hn⟩ := hdelete (ε/4) (by positivity)
  have ht := Metric.tendsto_nhds.mp (hlocal m) (ε/4) (by positivity)
  filter_upwards [hn,ht] with n h₁ h₂
  rw [Real.dist_eq] at h₂ ⊢
  have h₃ : |(f n-truncated m n) + (truncated m n-limTruncated m)| ≤
      |f n-truncated m n| + |truncated m n-limTruncated m| := abs_add_le _ _
  have h₄ : |((f n-truncated m n) + (truncated m n-limTruncated m)) +
      (limTruncated m-g)| ≤
      |(f n-truncated m n) + (truncated m n-limTruncated m)| + |limTruncated m-g| :=
    abs_add_le _ _
  have e : (f n-truncated m n) + (truncated m n-limTruncated m) + (limTruncated m-g) = f n-g := by ring
  rw [e] at h₄
  linarith

end MakWindow

namespace MakWindow

open Finset

/-- Uniform polynomial approximation by geometric partial sums in operator
norm. Multiplicative inverse comes from the actual geometric series. -/
theorem polynomial_inverse_bound {A : Type*} [NormedRing A] [NormOneClass A] [HasSummableGeomSeries A]
    (X : A) (q : ℝ) (hq : q < 1) (hX : ‖X‖ ≤ q) (m : ℕ) :
    ‖Ring.inverse (1-X) - ∑ j ∈ range m, X^j‖ ≤ q^m / (1-q) := by
  have hx : ‖X‖ < 1 := hX.trans_lt hq
  have hq0 : 0 ≤ q := (norm_nonneg X).trans hX
  have hs := hasSum_geom_series_inverse X hx
  rw [← hs.tsum_eq, ← (hs.summable.sum_add_tsum_nat_add m), add_sub_cancel_left]
  have hg : Summable (fun j : ℕ => q^(j+m)) := by
    simpa [pow_add] using (summable_geometric_of_lt_one hq0 hq).mul_right (q^m)
  have hp (j : ℕ) : ‖X^(j+m)‖ ≤ q^(j+m) :=
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)
  have hn : Summable (fun j : ℕ => ‖X^(j+m)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hg
  apply le_trans (norm_tsum_le_tsum_norm hn)
  calc
    _ ≤ ∑' j : ℕ, q^(j+m) := hn.tsum_le_tsum hp hg
    _ = _ := by
      simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hq0 hq, div_eq_mul_inv]
      ring

end MakWindow
