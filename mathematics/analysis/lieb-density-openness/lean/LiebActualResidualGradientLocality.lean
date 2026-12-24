import LiebActualSlackBGradient
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The key continuity argument in Lemma 4: bounded coefficients which
vanish at positive limiting fibres multiply a strongly converging L²
gradient; on limiting nodes the gradient is zero by locality. The
weighted gradient vanishes in actual squared-integral norm. -/

open Set Filter MeasureTheory
open scoped Topology

namespace LiebFiniteSpinSewing
noncomputable section

def slackResidualGradientCoefficient (δ r s : ℝ) : ℝ :=
  if 0<s ∧ r<s then min 1 (Real.sqrt ((s-r)/s)+δ) else 0

theorem actual_residual_gradient_coefficient_bounds (δ r s : ℝ) (hδ : 0≤δ) :
    0≤slackResidualGradientCoefficient δ r s ∧ slackResidualGradientCoefficient δ r s≤1 := by
  unfold slackResidualGradientCoefficient
  split_ifs
  · exact ⟨le_min zero_le_one (add_nonneg (Real.sqrt_nonneg _) hδ),min_le_left _ _⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem actual_residual_gradient_coefficient_tends_zero
    (δ r s : ℕ→ℝ) (v : ℝ) (hv : 0<v)
    (hδ₀ : ∀ n,0≤δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 v)) (hs : Tendsto s atTop (𝓝 v)) :
    Tendsto (fun n=>slackResidualGradientCoefficient (δ n) (r n) (s n)) atTop (𝓝 0) := by
  have hFrac : Tendsto (fun n=>(s n-r n)/s n) atTop (𝓝 0) := by
    have h := (hs.sub hr).div hs hv.ne'
    simpa only [sub_self,zero_div] using h
  have hRoot := (Real.continuous_sqrt.tendsto 0).comp hFrac
  have hSum : Tendsto (fun n=>Real.sqrt ((s n-r n)/s n)+δ n) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,zero_add] using hRoot.add hδ
  have hMn : Tendsto (fun n=>min 1 (Real.sqrt ((s n-r n)/s n)+δ n)) atTop (𝓝 0) := by
    simpa only [min_eq_right zero_le_one] using (tendsto_const_nhds (x:=1)).min hSum
  apply squeeze_zero (fun n=>(actual_residual_gradient_coefficient_bounds _ _ _ (hδ₀ n)).1) _ hMn
  intro n
  unfold slackResidualGradientCoefficient
  split_ifs
  · exact le_rfl
  · exact le_min zero_le_one (add_nonneg (Real.sqrt_nonneg _) (hδ₀ n))

theorem actual_weighted_gradient_vanishes_by_locality
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    (μ : Measure X) (a : ℕ→X→ℝ) (R : X→G) (Rn : ℕ→X→G)
    (hA : ∀ n,AEStronglyMeasurable (a n) μ) (hR : AEStronglyMeasurable R μ)
    (hRn : ∀ n,AEStronglyMeasurable (Rn n) μ)
    (hA01 : ∀ n x,0≤a n x ∧ a n x≤1)
    (hL : ∀ᵐ x ∂μ,R x=0 ∨ Tendsto (fun n=>a n x) atTop (𝓝 0))
    (hRI : Integrable (fun x=>‖R x‖^2) μ)
    (hRnI : ∀ n,Integrable (fun x=>‖Rn n x‖^2) μ)
    (hDiffI : ∀ n,Integrable (fun x=>‖Rn n x-R x‖^2) μ)
    (hStrong : Tendsto (fun n=>∫ x,‖Rn n x-R x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(a n x*‖Rn n x‖)^2 ∂μ) atTop (𝓝 0) := by
  let F (n : ℕ) (x : X) := (a n x*‖R x‖)^2
  let D (n : ℕ) (x : X) := ‖Rn n x-R x‖^2
  let B (n : ℕ) (x : X) := (a n x*‖Rn n x‖)^2
  have hFMeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    by simpa only [F,Pi.mul_apply,Pi.pow_apply] using ((hA n).mul hR.norm).pow 2
  have hFBound (n : ℕ) : ∀ᵐ x ∂μ,‖F n x‖≤‖R x‖^2 := by
    filter_upwards [] with x
    dsimp [F]
    rw [abs_of_nonneg (sq_nonneg _)]
    apply (sq_le_sq₀ (mul_nonneg (hA01 n x).1 (norm_nonneg _)) (norm_nonneg _)).mpr
    exact mul_le_of_le_one_left (norm_nonneg _) (hA01 n x).2
  have hFI (n : ℕ) : Integrable (F n) μ := hRI.mono' (hFMeas n) (hFBound n)
  have hFLim : ∀ᵐ x ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hL] with x hx
    rcases hx with hzero|h
    · simpa [F,hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))
    · have he := (h.mul (tendsto_const_nhds (x:=‖R x‖))).pow 2
      simpa only [F,zero_mul,zero_pow (by norm_num : (2:ℕ)≠0)] using he
  have hFReturn : Tendsto (fun n=>∫ x,F n x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ:=μ) (F:=F) (f:=fun _=>(0:ℝ))
        (fun x=>‖R x‖^2) hFMeas hRI hFBound hFLim
  have hBI (n : ℕ) : Integrable (B n) μ := by
    apply (hRnI n).mono'
      (by simpa only [B,Pi.mul_apply,Pi.pow_apply] using ((hA n).mul (hRn n).norm).pow 2)
    filter_upwards [] with x
    dsimp [B]
    rw [abs_of_nonneg (sq_nonneg _)]
    apply (sq_le_sq₀ (mul_nonneg (hA01 n x).1 (norm_nonneg _)) (norm_nonneg _)).mpr
    exact mul_le_of_le_one_left (norm_nonneg _) (hA01 n x).2
  have hDom (n : ℕ) (x : X) : B n x≤2*F n x+2*D n x := by
    have h := norm_add_le (Rn n x-R x) (R x)
    rw [sub_add_cancel] at h
    have hm := mul_le_mul_of_nonneg_left h (hA01 n x).1
    have hdm := mul_le_of_le_one_left (norm_nonneg (Rn n x-R x)) (hA01 n x).2
    have hB : a n x*‖Rn n x‖≤a n x*‖R x‖+‖Rn n x-R x‖ := by linarith only [hm,hdm,show a n x*(‖Rn n x-R x‖+‖R x‖)=a n x*‖Rn n x-R x‖+a n x*‖R x‖ by ring]
    have hSq := (sq_le_sq₀ (mul_nonneg (hA01 n x).1 (norm_nonneg _))
      (add_nonneg (mul_nonneg (hA01 n x).1 (norm_nonneg _)) (norm_nonneg _))).mpr hB
    dsimp [B,F,D]
    nlinarith only [hSq,sq_nonneg (a n x*‖R x‖-‖Rn n x-R x‖)]
  have hU (n : ℕ) : (∫ x,B n x ∂μ)≤2*(∫ x,F n x ∂μ)+2*(∫ x,D n x ∂μ) := by
    have h := integral_mono (hBI n) (((hFI n).const_mul 2).add ((hDiffI n).const_mul 2)) (hDom n)
    change (∫ x,B n x ∂μ)≤∫ x,2*F n x+2*D n x ∂μ at h
    rwa [integral_add ((hFI n).const_mul 2) ((hDiffI n).const_mul 2),integral_const_mul,integral_const_mul] at h
  have hUpper : Tendsto (fun n=>2*(∫ x,F n x ∂μ)+2*(∫ x,D n x ∂μ)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,add_zero] using
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hFReturn).add ((tendsto_const_nhds (x:=(2:ℝ))).mul hStrong)
  exact squeeze_zero (fun n=>integral_nonneg fun x=>sq_nonneg _) hU hUpper

#print axioms actual_residual_gradient_coefficient_bounds
#print axioms actual_residual_gradient_coefficient_tends_zero
#print axioms actual_weighted_gradient_vanishes_by_locality

end
end LiebFiniteSpinSewing
