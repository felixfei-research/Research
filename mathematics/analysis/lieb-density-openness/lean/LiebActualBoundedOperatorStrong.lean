import LiebActualSlackPhysicalProductJoint

/-! Strong L² convergence of actual bounded varying continuous-linear
operators acting on strong L² vectors. This will allow genuinely smooth
bounded truncation of the physical wavefunction before multiplying an
unbounded weak scalar derivative. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {X H G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem actual_bounded_CLM_L2_strong (μ : Measure X)
    (A : ℕ→X→H→L[ℝ]G) (A0 : X→H→L[ℝ]G)
    (W : ℕ→X→H) (W0 : X→H)
    (C : ℝ) (hC : 0≤C)
    (hA : ∀ n x,‖A n x‖≤C) (hA0 : ∀ x,‖A0 x‖≤C)
    (hAm : ∀ n,AEStronglyMeasurable (A n) μ) (hA0m : AEStronglyMeasurable A0 μ)
    (hW : ∀ n,MemLp (W n) 2 μ) (hW0 : MemLp W0 2 μ)
    (hS : Tendsto (fun n=>∫ x,‖W n x-W0 x‖^2 ∂μ) atTop (𝓝 0))
    (hPt : ∀ᵐ x ∂μ,Tendsto (fun n=>A n x) atTop (𝓝 (A0 x))) :
    Tendsto (fun n=>∫ x,‖A n x (W n x)-A0 x (W0 x)‖^2 ∂μ) atTop (𝓝 0) := by
  have hEval : Continuous (fun p : (H→L[ℝ]G)×H=>p.1 p.2) := continuous_fst.clm_apply continuous_snd
  let U n x := A n x (W n x-W0 x)
  let V n x := (A n x-A0 x) (W0 x)
  have hu n : AEStronglyMeasurable (U n) μ := by
    exact hEval.comp_aestronglyMeasurable ((hAm n).prodMk (((hW n).sub hW0).aestronglyMeasurable))
  have hv n : AEStronglyMeasurable (V n) μ := by
    exact hEval.comp_aestronglyMeasurable (((hAm n).sub hA0m).prodMk hW0.aestronglyMeasurable)
  have hUM n : MemLp (U n) 2 μ := by
    apply ((hW n).sub hW0).of_le_mul (hu n) (c:=C)
    filter_upwards [] with x
    exact ((A n x).le_opNorm (W n x-W0 x)).trans (mul_le_mul_of_nonneg_right (hA n x) (norm_nonneg _))
  have hVM n : MemLp (V n) 2 μ := by
    apply hW0.of_le_mul (hv n) (c:=2*C)
    filter_upwards [] with x
    exact ((A n x-A0 x).le_opNorm (W0 x)).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (show ‖A n x‖+‖A0 x‖≤2*C by linarith only [hA n x,hA0 x])) (norm_nonneg _))
  have hUB n : (∫ x,‖U n x‖^2 ∂μ)≤C^2*(∫ x,‖W n x-W0 x‖^2 ∂μ) := by
    rw [←integral_const_mul]
    apply integral_mono ((memLp_two_iff_integrable_sq_norm (hu n)).mp (hUM n))
      (((memLp_two_iff_integrable_sq_norm ((hW n).sub hW0).aestronglyMeasurable).mp ((hW n).sub hW0)).const_mul _)
    intro x
    have h := ((A n x).le_opNorm (W n x-W0 x)).trans (mul_le_mul_of_nonneg_right (hA n x) (norm_nonneg _))
    change ‖U n x‖^2≤_
    have he := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr h
    simpa only [mul_pow,U] using he
  have hUS : Tendsto (fun n=>∫ x,‖U n x-0‖^2 ∂μ) atTop (𝓝 0) := by
    simp only [sub_zero]
    exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hUB (by simpa only [mul_zero] using hS.const_mul (C^2))
  have hVS : Tendsto (fun n=>∫ x,‖V n x-0‖^2 ∂μ) atTop (𝓝 0) := by
    simp only [sub_zero]
    have h := tendsto_integral_of_dominated_convergence (fun x=>(2*C)^2*‖W0 x‖^2)
      (fun n=>(hv n).norm.pow 2)
      (((memLp_two_iff_integrable_sq_norm hW0.aestronglyMeasurable).mp hW0).const_mul _)
      (fun n=>Eventually.of_forall fun x=>by
        change ‖‖V n x‖^2‖≤(2*C)^2*‖W0 x‖^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have ht := ((A n x-A0 x).le_opNorm (W0 x)).trans
          (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (show ‖A n x‖+‖A0 x‖≤2*C by linarith only [hA n x,hA0 x])) (norm_nonneg _))
        simpa only [mul_pow,V] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity : 0≤2*C) (norm_nonneg _))).mpr ht)
      (by
        filter_upwards [hPt] with x hx
        have ht : Tendsto (fun n=>(A n x-A0 x) (W0 x)) atTop (𝓝 (0:G)) := by
          have h0 := (hx.sub (tendsto_const_nhds (x:=A0 x))).prodMk_nhds (tendsto_const_nhds (x:=W0 x))
          simpa only [sub_self,ContinuousLinearMap.zero_apply] using (hEval.tendsto _).comp h0
        simpa only [norm_zero,zero_pow (by decide : 2≠0),V] using ht.norm.pow 2)
    simpa only [integral_zero] using h
  have h := actual_L2_addition_from_strong μ U V (fun _=>0) (fun _=>0) hu hv
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun n=>(memLp_two_iff_integrable_sq_norm (hu n)).mp (hUM n))
    (fun n=>(memLp_two_iff_integrable_sq_norm (hv n)).mp (hVM n))
    (by simp) (by simp) hUS hVS
  apply h.congr'
  filter_upwards [] with n
  apply integral_congr_ae
  filter_upwards [] with x
  have he : U n x+V n x=A n x (W n x)-A0 x (W0 x) := by
    simp [U,V,map_sub,ContinuousLinearMap.sub_apply]
  simp only [he,add_zero,sub_zero]
#print axioms actual_bounded_CLM_L2_strong
end LiebFiniteSpinSewing
