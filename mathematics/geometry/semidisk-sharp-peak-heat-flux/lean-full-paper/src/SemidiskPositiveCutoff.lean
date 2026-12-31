import SemidiskZeroLevelCutoff
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def positiveProbe (δ x:ℝ) := x^2/(x^2+δ^2)
def positiveProbeDeriv (δ x:ℝ) := 2*x*δ^2/(x^2+δ^2)^2

theorem positiveProbe_contDiff {δ:ℝ} (hδ:0<δ) : ContDiff ℝ ∞ (positiveProbe δ) := by
  unfold positiveProbe
  exact ContDiff.div (by fun_prop) (by fun_prop) (fun x=>by positivity)

theorem positiveProbe_zero (δ:ℝ) : positiveProbe δ 0=0 := by simp [positiveProbe]

theorem positiveProbe_deriv {δ:ℝ} (hδ:0<δ) (x:ℝ) : HasDerivAt (positiveProbe δ) (positiveProbeDeriv δ x) x := by
  have H:=(hasDerivAt_pow 2 x).div ((hasDerivAt_pow 2 x).add_const (δ^2)) (by positivity)
  convert H using 1
  unfold positiveProbeDeriv
  norm_num
  ring

theorem positiveProbe_bounds {δ:ℝ} (hδ:0<δ) (x:ℝ) : 0≤positiveProbe δ x ∧ positiveProbe δ x≤1 := by
  have hp:0<x^2+δ^2:=by positivity
  unfold positiveProbe
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith [sq_nonneg δ])⟩

theorem positiveProbe_deriv_nonneg {δ:ℝ} (hδ:0<δ) {x:ℝ} (hx:0≤x) : 0≤positiveProbeDeriv δ x := by
  unfold positiveProbeDeriv;positivity

theorem positiveProbe_deriv_le {δ:ℝ} (hδ:0<δ) (x:ℝ) : |positiveProbeDeriv δ x|≤δ⁻¹ := by
  have hp:0<x^2+δ^2:=by positivity
  rw [positiveProbeDeriv,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),abs_of_nonneg (sq_nonneg δ),abs_of_nonneg (sq_nonneg (x^2+δ^2))]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  have H:2*|x| *δ≤x^2+δ^2:=by nlinarith [sq_nonneg (|x|-δ),sq_abs x]
  have h1 : 2*|x| *δ^2≤δ*(x^2+δ^2) := by nlinarith only [mul_le_mul_of_nonneg_left H hδ.le]
  have h2 : δ*(x^2+δ^2)≤δ⁻¹*(x^2+δ^2)^2 := by
    apply (mul_le_mul_left hδ).mp
    rw [show δ*(δ⁻¹*(x^2+δ^2)^2)=(x^2+δ^2)^2 by field_simp]
    nlinarith [mul_nonneg (sq_nonneg x) hp.le]
  exact h1.trans h2

theorem positiveProbe_lip {δ:ℝ} (hδ:0<δ) (x y:ℝ) : |positiveProbe δ x-positiveProbe δ y|≤δ⁻¹*|x-y| := by
  let C:NNReal:=⟨δ⁻¹,inv_nonneg.mpr hδ.le⟩
  have H := lipschitzWith_of_nnnorm_deriv_le (C:=C) ((positiveProbe_contDiff hδ).differentiable (by simp))
    (fun z=>by
      change ‖deriv (positiveProbe δ) z‖≤δ⁻¹
      rw [(positiveProbe_deriv hδ z).deriv,Real.norm_eq_abs]
      exact positiveProbe_deriv_le hδ z)
  simpa [Real.dist_eq,C] using H.dist_le_mul x y

theorem positiveProbe_tendsto (x:ℝ) : Tendsto (fun n=>positiveProbe (absDelta n) x) atTop (𝓝 (if x=0 then 0 else 1)) := by
  by_cases hx:x=0
  · simp [hx,positiveProbe_zero]
  · rw [if_neg hx]
    unfold positiveProbe
    have H0:=absDelta_tendsto.pow 2
    have H1 : Tendsto (fun n=>x^2+absDelta n^2) atTop (𝓝 (x^2)) := by simpa using tendsto_const_nhds.add H0
    have H := (tendsto_const_nhds (x:=x^2)).div H1 (pow_ne_zero _ hx)
    rw [div_self (pow_ne_zero _ hx)] at H
    exact H

#print axioms positiveProbe_deriv
#print axioms positiveProbe_deriv_nonneg
#print axioms positiveProbe_lip
#print axioms positiveProbe_tendsto
end SemidiskPhysical
