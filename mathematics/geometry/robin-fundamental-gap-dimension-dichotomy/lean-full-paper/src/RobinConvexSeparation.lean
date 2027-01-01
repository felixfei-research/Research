import RobinAmbientGraph
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem compact_convex_nearest_support (K : Set (Point dim)) (hK : IsCompact K) (hcv : Convex ℝ K) (hne : K.Nonempty)
    (x : Point dim) :
    ∃ p∈K, (∀ y∈K,‖x-p‖≤‖x-y‖) ∧ ∀ y∈K,⟪x-p,y-p⟫_ℝ≤0 := by
  obtain ⟨p,hp,hmin⟩:=hK.exists_isMinOn hne ((continuous_const.sub continuous_id).norm : Continuous (fun y : Point dim=>‖x-y‖)).continuousOn
  have hMin (y : Point dim) (hy : y∈K) : ‖x-p‖≤‖x-y‖ := hmin hy
  refine ⟨p,hp,hMin,fun y hy=>?_⟩
  by_contra! h
  let a := ⟪x-p,y-p⟫_ℝ
  let b := ‖y-p‖^2
  have ha : 0<a := h
  have hb : 0≤b := sq_nonneg _
  let t := min 1 (a/(b+1))
  have ht : 0<t := lt_min zero_lt_one (by positivity)
  have ht1 : t≤1 := min_le_left _ _
  have htB : t*b≤a := by
    have H := (le_div_iff₀ (show 0<b+1 by positivity)).mp (min_le_right (1:ℝ) (a/(b+1)))
    change t*(b+1)≤a at H
    nlinarith
  have hPt : p+t•(y-p)∈K := by
    have H := hcv hp hy (show 0≤1-t by linarith) ht.le (show 1-t+t=1 by ring)
    convert H using 1
    module
  have H := pow_le_pow_left₀ (norm_nonneg _) (hMin (p+t•(y-p)) hPt) 2
  have he : x-(p+t•(y-p))=(x-p)-t•(y-p) := by module
  rw [he,norm_sub_sq_real (x-p) (t•(y-p)),real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_pow] at H
  change ‖x-p‖^2≤‖x-p‖^2-2*(t*a)+t^2*b at H
  have hh := mul_le_mul_of_nonneg_left htB ht.le
  nlinarith [mul_pos ht ha]
#print axioms compact_convex_nearest_support
end RobinFull
