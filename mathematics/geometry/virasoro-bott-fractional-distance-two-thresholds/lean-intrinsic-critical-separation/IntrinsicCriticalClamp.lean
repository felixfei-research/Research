import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section
namespace VirasoroCritical

/-- A globally smooth time reparametrization which stays inside an
actual smooth leg and is exactly the identity on a neighborhood of
the specified interior time. -/
theorem interior_leg_smooth_time_clamp {T t : ℝ} (ht : t∈Ioo 0 T) :
    ∃ r : ℝ→ℝ, ContDiff ℝ ∞ r ∧ (∀ s, r s∈Ioo 0 T) ∧ r =ᶠ[𝓝 t] id := by
  let ε : ℝ := min t (T-t)/2
  have he : 0<ε := div_pos (lt_min ht.1 (sub_pos.mpr ht.2)) (by norm_num)
  have h₁ : ε<t := by
    have hh := min_le_left t (T-t)
    dsimp [ε]
    linarith [ht.1]
  have h₂ : ε<T-t := by
    have hh := min_le_right t (T-t)
    dsimp [ε]
    linarith [ht.2]
  let χ : ContDiffBump t :=
    ⟨ε/2,ε,div_pos he (by norm_num),by linarith⟩
  let r := fun s : ℝ => t+χ s*(s-t)
  refine ⟨r,contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro s
    by_cases h : ε≤dist s t
    · have hc := χ.zero_of_le_dist h
      simpa [r,hc] using ht
    · have hr : |s-t|<ε := by simpa [Real.dist_eq] using lt_of_not_ge h
      have hm : |χ s*(s-t)|<ε := by
        rw [abs_mul,abs_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans_lt hr
      rcases abs_lt.mp hm with ⟨a,b⟩
      exact ⟨by dsimp [r]; linarith,by dsimp [r]; linarith⟩
  · filter_upwards [χ.eventuallyEq_one] with s hs
    simp only [r,id_eq] at *
    change χ s = (1 : ℝ) at hs
    rw [hs]
    ring

#print axioms interior_leg_smooth_time_clamp
end VirasoroCritical
