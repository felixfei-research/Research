import WassersteinHermiteNecessityDraft
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1400000 in
theorem divergence_annihilates_smooth_potential (μ : Measure E)
    (W : E → E) (hW : AEStronglyMeasurable W μ) (hdiv : ZeroWeightedDivergence μ W)
    (F : E → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F)
    (h1 : Integrable (fun x=>‖fderiv ℝ F x‖*‖W x‖) μ)
    (h2 : Integrable (fun x=>‖F x‖*‖W x‖) μ) :
    (∫ x, fderiv ℝ F x (W x) ∂μ)=0 := by
  let κ : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  let s : ℕ → ℝ := fun n=>(n+1:ℝ)⁻¹
  let ks (n : ℕ) (x : E) := κ (s n • x)
  let f (n : ℕ) (x : E) := ks n x*F x
  have hpos (n : ℕ) : 0<s n := by dsimp [s]; positivity
  have hsle (n : ℕ) : s n≤1 := by dsimp [s]; apply inv_le_one_of_one_le₀; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hks (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (ks n) :=
    κ.contDiff.comp (contDiff_id.const_smul _)
  have hf (n : ℕ) : SmoothTest (f n) := by
    refine ⟨(hks n).mul hF,?_⟩
    apply HasCompactSupport.intro (K := closedBall 0 (2/(s n))) (isCompact_closedBall _ _)
    intro x hx
    have hh : 2 ≤ ‖s n • x‖ := by
      simp only [mem_closedBall,dist_zero_right,not_le] at hx
      rw [norm_smul,Real.norm_of_nonneg (hpos n).le]
      have := (div_lt_iff₀ (hpos n)).mp hx
      nlinarith
    have hz := κ.zero_of_le_dist (x:=s n • x) (by simpa [κ] using hh)
    simp [f,ks,hz]
  have hκ' : Continuous (fderiv ℝ (κ : E → ℝ)) :=
    (κ.contDiff (n:=1)).continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := (κ.hasCompactSupport.fderiv (𝕜:=ℝ)).image hκ'.norm |>.bddAbove
  let M' := max 0 M
  have hnorm (x : E) : ‖fderiv ℝ (κ : E → ℝ) x‖ ≤ M' := by
    by_cases hx : x∈tsupport (fderiv ℝ (κ : E → ℝ))
    · exact (hM ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact le_max_left _ _
  have hk_bound (n : ℕ) (x : E) : ‖fderiv ℝ (ks n) x‖≤M' := by
    have h := ((κ.contDiff (n:=1)).differentiable (by simp) (s n • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (s n))
    change HasFDerivAt (ks n) _ x at h
    rw [h.fderiv]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    simp only [norm_smul,Real.norm_of_nonneg (hpos n).le,ContinuousLinearMap.norm_id_le] 
    calc
      _ ≤ ‖fderiv ℝ (κ : E → ℝ) (s n • x)‖ * (s n*1) := by
        gcongr
        exact ContinuousLinearMap.norm_id_le
      _ ≤ M' := by rw [mul_one]; exact (mul_le_of_le_one_right (norm_nonneg _) (hsle n)).trans (hnorm _)
  have hDF : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x=>fderiv ℝ (f n) x (W x)) μ :=
    (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hW
      (((hf n).1.continuous_fderiv (by simp)).aestronglyMeasurable)
  let B := fun x=>‖fderiv ℝ F x‖*‖W x‖+M'*(‖F x‖*‖W x‖)
  have hB : Integrable B μ := h1.add (h2.const_mul M')
  have hbound (n : ℕ) (x : E) : ‖fderiv ℝ (f n) x (W x)‖≤ B x := by
    have h := (((hks n).differentiable (by simp) x).hasFDerivAt.mul
      ((hF.differentiable (by simp) x).hasFDerivAt))
    change HasFDerivAt (f n) _ x at h
    rw [h.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
    apply (norm_add_le _ _).trans
    simp only [norm_smul]
    have hk : ‖ks n x‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg κ.nonneg]
      exact κ.le_one
    unfold B
    calc
      _ ≤ 1*(‖fderiv ℝ F x‖*‖W x‖) + ‖F x‖*(M'*‖W x‖) := by
        gcongr
        · exact (fderiv ℝ F x).le_opNorm _
        · exact ((fderiv ℝ (ks n) x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hk_bound n x) (norm_nonneg _))
      _ = B x := by dsimp only [B]; ring
  have hlim (x : E) : Tendsto (fun n : ℕ => fderiv ℝ (f n) x (W x)) atTop
      (𝓝 (fderiv ℝ F x (W x))) := by
    have hsn : Tendsto s atTop (𝓝 0) := by
      apply tendsto_inv_atTop_zero.comp
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hsmall : ∀ᶠ n in atTop, s n • x ∈ ball (0:E) κ.rIn :=
      (show Tendsto (fun n => s n • x) atTop (𝓝 (0:E)) by simpa using hsn.smul_const x).eventually
        (ball_mem_nhds (0:E) κ.rIn_pos)
    refine tendsto_const_nhds.congr' (hsmall.mono (fun n hn => ?_))
    have hb : ∀ᶠ y in 𝓝 x, s n • y ∈ ball (0:E) κ.rIn :=
      (continuous_id.const_smul (s n)).continuousAt.eventually (isOpen_ball.mem_nhds hn)
    have he : f n =ᶠ[𝓝 x] F := hb.mono (fun y hy => by
      have hh := κ.one_of_mem_closedBall (ball_subset_closedBall hy)
      simp [f,ks,hh])
    exact congrArg (fun g : E →L[ℝ] ℝ => g (W x))
      ((hF.differentiable (by simp) x).hasFDerivAt.congr_of_eventuallyEq he).fderiv.symm
  have hlimI := tendsto_integral_filter_of_dominated_convergence B
    (.of_forall hmeas) (.of_forall fun n => .of_forall (hbound n)) hB (.of_forall hlim)
  have hz : (fun n : ℕ => ∫ x, fderiv ℝ (f n) x (W x) ∂μ) = (fun _=>0) :=
    funext fun n=>hdiv _ (hf n)
  rw [hz] at hlimI
  exact (tendsto_nhds_unique hlimI tendsto_const_nhds)

#print axioms divergence_annihilates_smooth_potential
end WassersteinHermite
