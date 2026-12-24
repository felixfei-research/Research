import LiebActualHarrimanCDFDerivativeContinuity

/-! Actual bounded complex phase multipliers preserve strong L²
convergence. The proof keeps the varying amplitude error separate
from the fixed-amplitude dominated convergence, as needed for the
Harriman orbitals and their differentiated terms. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_complex_multiplier_L2_continuity
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : ℕ→X→ℂ) (b : X→ℂ) (V : ℕ→X→ℂ) (v : X→ℂ) (K : ℝ) (hK : 0≤K)
    (hB : ∀ n x,‖B n x‖≤K) (hb : ∀ x,‖b x‖≤K)
    (hBM : ∀ n,AEStronglyMeasurable (B n) μ) (hbm : AEStronglyMeasurable b μ)
    (hVM : ∀ n,AEStronglyMeasurable (V n) μ) (hvm : AEStronglyMeasurable v μ)
    (hvI : Integrable (fun x=>‖v x‖^2) μ)
    (hDiff : ∀ n,Integrable (fun x=>‖V n x-v x‖^2) μ)
    (hStrong : Tendsto (fun n=>∫ x,‖V n x-v x‖^2 ∂μ) atTop (𝓝 0))
    (hLim : ∀ᵐ x ∂μ,Tendsto (fun n=>B n x) atTop (𝓝 (b x))) :
    Tendsto (fun n=>∫ x,‖B n x*V n x-b x*v x‖^2 ∂μ) atTop (𝓝 0) := by
  let A (n : ℕ) (x : X) := B n x*(V n x-v x)
  let D (n : ℕ) (x : X) := (B n x-b x)*v x
  have hA (n x) : ‖A n x‖^2≤K^2*‖V n x-v x‖^2 := by
    unfold A
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hK).mpr (hB n x)) (sq_nonneg _)
  have hD (n x) : ‖D n x‖^2≤(2*K)^2*‖v x‖^2 := by
    have h : ‖B n x-b x‖≤2*K := (norm_sub_le (B n x) (b x)).trans (by linarith only [hB n x,hb x])
    unfold D
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h) (sq_nonneg _)
  have hAm (n) : AEStronglyMeasurable (A n) μ := (hBM n).mul ((hVM n).sub hvm)
  have hDm (n) : AEStronglyMeasurable (D n) μ := ((hBM n).sub hbm).mul hvm
  have hAI (n) : Integrable (fun x=>‖A n x‖^2) μ := by
    apply ((hDiff n).const_mul (K^2)).mono' ((hAm n).norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hA n x
  have hDI (n) : Integrable (fun x=>‖D n x‖^2) μ := by
    apply (hvI.const_mul ((2*K)^2)).mono' ((hDm n).norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hD n x
  have hAS : Tendsto (fun n=>∫ x,‖A n x‖^2 ∂μ) atTop (𝓝 0) := by
    have hTop : Tendsto (fun n=>K^2*(∫ x,‖V n x-v x‖^2 ∂μ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x:=K^2)).mul hStrong
    apply squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) _ hTop
    intro n
    have h := integral_mono (hAI n) ((hDiff n).const_mul (K^2)) (hA n)
    change (∫ x,‖A n x‖^2 ∂μ)≤∫ x,K^2*‖V n x-v x‖^2 ∂μ at h
    rwa [integral_const_mul] at h
  have hDL : ∀ᵐ x ∂μ,Tendsto (fun n=>‖D n x‖^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hLim] with x hx
    simpa only [D,sub_self,zero_mul,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)] using
      (((hx.sub (tendsto_const_nhds (x:=b x))).mul (tendsto_const_nhds (x:=v x))).norm.pow 2)
  have hDS : Tendsto (fun n=>∫ x,‖D n x‖^2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x=>(2*K)^2*‖v x‖^2)
      (fun n=>(hDm n).norm.pow 2) (hvI.const_mul ((2*K)^2))
      (fun n=>Filter.Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hD n x) hDL
    simpa only [integral_zero] using h
  have hEq (n x) : B n x*V n x-b x*v x=A n x+D n x := by
    unfold A D
    ring
  have hP (n x) : ‖B n x*V n x-b x*v x‖^2≤2*‖A n x‖^2+2*‖D n x‖^2 := by
    rw [hEq]
    have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_add_le (A n x) (D n x))
    nlinarith only [h,sq_nonneg (‖A n x‖-‖D n x‖)]
  have hI (n) : Integrable (fun x=>‖B n x*V n x-b x*v x‖^2) μ := by
    have hm : AEStronglyMeasurable (fun x=>B n x*V n x-b x*v x) μ :=
      ((hBM n).mul (hVM n)).sub (hbm.mul hvm)
    apply (((hAI n).const_mul 2).add ((hDI n).const_mul 2)).mono' (hm.norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hP n x
  have hUp (n) : (∫ x,‖B n x*V n x-b x*v x‖^2 ∂μ)≤
      2*(∫ x,‖A n x‖^2 ∂μ)+2*(∫ x,‖D n x‖^2 ∂μ) := by
    have h := integral_mono (hI n) (((hAI n).const_mul 2).add ((hDI n).const_mul 2)) (hP n)
    change (∫ x,‖B n x*V n x-b x*v x‖^2 ∂μ)≤∫ x,2*‖A n x‖^2+2*‖D n x‖^2 ∂μ at h
    rwa [integral_add ((hAI n).const_mul 2) ((hDI n).const_mul 2),integral_const_mul,integral_const_mul] at h
  have hUpLim : Tendsto (fun n=>2*(∫ x,‖A n x‖^2 ∂μ)+2*(∫ x,‖D n x‖^2 ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((tendsto_const_nhds (x:=(2:ℝ))).mul hAS).add
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hDS)
  exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hUp hUpLim

#print axioms actual_complex_multiplier_L2_continuity
end
end LiebFiniteSpinSewing
