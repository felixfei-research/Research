import LiebActualSlackLossContinuity

/-! The literal positive-slack weighted gradients of θ and h in
Lemma 4. Generic strong L² operations and bounded variable multipliers
close the continuity argument under the actual weak derivative/minimum
realization and zero-set locality. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_L2_subtract_limits
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    (μ : Measure X) (A B : ℕ→X→G) (a b : X→G)
    (hAI : ∀ n,Integrable (fun x=>‖A n x-a x‖^2) μ)
    (hBI : ∀ n,Integrable (fun x=>‖B n x-b x‖^2) μ)
    (hCI : ∀ n,Integrable (fun x=>‖(A n x-B n x)-(a x-b x)‖^2) μ)
    (hA : Tendsto (fun n=>∫ x,‖A n x-a x‖^2 ∂μ) atTop (𝓝 0))
    (hB : Tendsto (fun n=>∫ x,‖B n x-b x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖(A n x-B n x)-(a x-b x)‖^2 ∂μ) atTop (𝓝 0) := by
  have hP (n x) : ‖(A n x-B n x)-(a x-b x)‖^2≤2*‖A n x-a x‖^2+2*‖B n x-b x‖^2 := by
    rw [show (A n x-B n x)-(a x-b x)=(A n x-a x)-(B n x-b x) by abel]
    have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_sub_le (A n x-a x) (B n x-b x))
    nlinarith only [h,sq_nonneg (‖A n x-a x‖-‖B n x-b x‖)]
  have hU (n) : (∫ x,‖(A n x-B n x)-(a x-b x)‖^2 ∂μ)≤
      2*(∫ x,‖A n x-a x‖^2 ∂μ)+2*(∫ x,‖B n x-b x‖^2 ∂μ) := by
    have h := integral_mono (hCI n) (((hAI n).const_mul 2).add ((hBI n).const_mul 2)) (hP n)
    change (∫ x,‖(A n x-B n x)-(a x-b x)‖^2 ∂μ)≤
      ∫ x,2*‖A n x-a x‖^2+2*‖B n x-b x‖^2 ∂μ at h
    rw [integral_add ((hAI n).const_mul 2) ((hBI n).const_mul 2),integral_const_mul,integral_const_mul] at h
    exact h
  have hT : Tendsto (fun n=>2*(∫ x,‖A n x-a x‖^2 ∂μ)+2*(∫ x,‖B n x-b x‖^2 ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((tendsto_const_nhds (x:=(2:ℝ))).mul hA).add
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hB)
  exact squeeze_zero (fun n=>integral_nonneg fun x=>sq_nonneg _) hU hT

def slackMinRatio (r s : ℝ) : ℝ := if 0<r then min r s/r else 0

theorem actual_slack_min_ratio_bounds (r s : ℝ) (hr : 0≤r) (hs : 0≤s) :
    0≤slackMinRatio r s ∧ slackMinRatio r s≤1 := by
  unfold slackMinRatio
  split_ifs with h
  · exact ⟨div_nonneg (le_min hr hs) h.le,(div_le_iff₀ h).mpr (by simpa only [one_mul] using min_le_left r s)⟩
  · norm_num

theorem actual_slack_min_ratio_positive_limit (r s : ℕ→ℝ) (r0 s0 : ℝ)
    (hr0 : 0<r0) (hr : Tendsto r atTop (𝓝 r0)) (hs : Tendsto s atTop (𝓝 s0)) :
    Tendsto (fun n=>slackMinRatio (r n) (s n)) atTop (𝓝 (slackMinRatio r0 s0)) := by
  rw [slackMinRatio,if_pos hr0]
  have h := (hr.min hs).div hr hr0.ne'
  apply h.congr'
  filter_upwards [hr.eventually (lt_mem_nhds hr0)] with n hn
  simp [slackMinRatio,hn]

theorem actual_slack_positive_theta_limit
    (δ r s : ℕ→ℝ) (δ0 r0 s0 : ℝ) (hr0 : 0<r0)
    (hδ : Tendsto δ atTop (𝓝 δ0)) (hr : Tendsto r atTop (𝓝 r0)) (hs : Tendsto s atTop (𝓝 s0)) :
    Tendsto (fun n=>slackTheta (δ n) (r n) (s n)) atTop (𝓝 (slackTheta δ0 r0 s0)) ∧
    Tendsto (fun n=>slackH (δ n) (r n) (s n)) atTop (𝓝 (slackH δ0 r0 s0)) := by
  have hC : Tendsto (fun n=>slackC (δ n)) atTop (𝓝 (slackC δ0)) := by
    unfold slackC
    exact (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x:=(1:ℝ))).sub (hδ.pow 2))
  have he := (hC.mul (hr.min hs)).div hr hr0.ne'
  have hθ : Tendsto (fun n=>slackTheta (δ n) (r n) (s n)) atTop (𝓝 (slackTheta δ0 r0 s0)) := by
    rw [slackTheta,if_pos hr0]
    apply he.congr'
    filter_upwards [hr.eventually (lt_mem_nhds hr0)] with n hn
    simp [slackTheta,hn]
  exact ⟨hθ,(Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x:=(1:ℝ))).sub (hθ.pow 2))⟩

theorem actual_weighted_theta_L2_continuity
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X)
    (r s : ℕ→X→ℝ) (r0 s0 : X→ℝ) (δ : ℕ→ℝ) (δ0 : ℝ)
    (R M : ℕ→X→G) (R0 M0 : X→G)
    (hr : ∀ n x,0≤r n x) (hs : ∀ n x,0≤s n x) (hr0 : ∀ x,0≤r0 x) (hs0 : ∀ x,0≤s0 x)
    (hPoint : ∀ᵐ x ∂μ,Tendsto (fun n=>r n x) atTop (𝓝 (r0 x)) ∧
      Tendsto (fun n=>s n x) atTop (𝓝 (s0 x)))
    (hLocality : ∀ᵐ x ∂μ,r0 x=0→R0 x=0 ∧ M0 x=0)
    (hδ : Tendsto δ atTop (𝓝 δ0))
    (hrm : ∀ n,Measurable (r n)) (hsm : ∀ n,Measurable (s n))
    (hr0m : Measurable r0) (hs0m : Measurable s0)
    (hRM : ∀ n,AEStronglyMeasurable (R n) μ) (hR0M : AEStronglyMeasurable R0 μ)
    (hMM : ∀ n,AEStronglyMeasurable (M n) μ) (hM0M : AEStronglyMeasurable M0 μ)
    (hRI : ∀ n,Integrable (fun x=>‖R n x‖^2) μ)
    (hR0I : Integrable (fun x=>‖R0 x‖^2) μ)
    (hMI : ∀ n,Integrable (fun x=>‖M n x‖^2) μ)
    (hM0I : Integrable (fun x=>‖M0 x‖^2) μ)
    (hRDiffI : ∀ n,Integrable (fun x=>‖R n x-R0 x‖^2) μ)
    (hMDiffI : ∀ n,Integrable (fun x=>‖M n x-M0 x‖^2) μ)
    (hRStrong : Tendsto (fun n=>∫ x,‖R n x-R0 x‖^2 ∂μ) atTop (𝓝 0))
    (hMStrong : Tendsto (fun n=>∫ x,‖M n x-M0 x‖^2 ∂μ) atTop (𝓝 0)) :
    let D (n : ℕ) (x : X) := M n x-slackMinRatio (r n x) (s n x) • R n x
    let D0 (x : X) := M0 x-slackMinRatio (r0 x) (s0 x) • R0 x
    Tendsto (fun n=>∫ x,‖slackC (δ n) • D n x-slackC δ0 • D0 x‖^2 ∂μ) atTop (𝓝 0) := by
  let B (n : ℕ) (x : X) := slackMinRatio (r n x) (s n x)
  let b (x : X) := slackMinRatio (r0 x) (s0 x)
  let V (n : ℕ) (x : X) := B n x • R n x
  let v (x : X) := b x • R0 x
  let D (n : ℕ) (x : X) := M n x-V n x
  let D0 (x : X) := M0 x-v x
  have hB (n x) := actual_slack_min_ratio_bounds (r n x) (s n x) (hr n x) (hs n x)
  have hb (x) := actual_slack_min_ratio_bounds (r0 x) (s0 x) (hr0 x) (hs0 x)
  have hBM (rv sv : X→ℝ) (hrv : Measurable rv) (hsv : Measurable sv) :
      AEStronglyMeasurable (fun x=>slackMinRatio (rv x) (sv x)) μ := by
    apply Measurable.aestronglyMeasurable
    exact (((hrv.min hsv).div hrv).ite (measurableSet_lt measurable_const hrv) measurable_const)
  have hBm (n) : AEStronglyMeasurable (B n) μ := hBM (r n) (s n) (hrm n) (hsm n)
  have hbm : AEStronglyMeasurable b μ := hBM r0 s0 hr0m hs0m
  have hVm (n) : AEStronglyMeasurable (V n) μ := (hBm n).smul (hRM n)
  have hvm : AEStronglyMeasurable v μ := hbm.smul hR0M
  have hVI (n) : Integrable (fun x=>‖V n x‖^2) μ := by
    apply (hRI n).mono' ((hVm n).norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change ‖B n x • R n x‖^2≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hB n x).1]
    exact (sq_le_sq₀ (mul_nonneg (hB n x).1 (norm_nonneg _)) (norm_nonneg _)).mpr
      (mul_le_of_le_one_left (norm_nonneg _) (hB n x).2)
  have hvI : Integrable (fun x=>‖v x‖^2) μ := by
    apply hR0I.mono' (hvm.norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change ‖b x • R0 x‖^2≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact (sq_le_sq₀ (mul_nonneg (hb x).1 (norm_nonneg _)) (norm_nonneg _)).mpr
      (mul_le_of_le_one_left (norm_nonneg _) (hb x).2)
  have hLimit : ∀ᵐ x ∂μ,R0 x=0 ∨ Tendsto (fun n=>B n x) atTop (𝓝 (b x)) := by
    filter_upwards [hPoint,hLocality] with x hx hz
    by_cases hp : r0 x=0
    · exact Or.inl (hz hp).1
    · exact Or.inr (actual_slack_min_ratio_positive_limit (fun n=>r n x) (fun n=>s n x) (r0 x) (s0 x)
        (lt_of_le_of_ne (hr0 x) (Ne.symm hp)) hx.1 hx.2)
  have hVStrong := actual_variable_bounded_product_L2_limit μ B b hb hbm R0 R hB hBm hR0M hRM
    hR0I hRI hRDiffI hRStrong hLimit
  have hSubInt {A B : X→G} (hA : AEStronglyMeasurable A μ) (hB' : AEStronglyMeasurable B μ)
      (hAI : Integrable (fun x=>‖A x‖^2) μ) (hBI' : Integrable (fun x=>‖B x‖^2) μ) :
      Integrable (fun x=>‖A x-B x‖^2) μ := by
    apply ((hAI.const_mul 2).add (hBI'.const_mul 2)).mono' ((hA.sub hB').norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_sub_le (A x) (B x))
    change ‖A x-B x‖^2≤2*‖A x‖^2+2*‖B x‖^2
    nlinarith only [h,sq_nonneg (‖A x‖-‖B x‖)]
  have hVDiffI (n) := hSubInt (hVm n) hvm (hVI n) hvI
  have hDm (n) : AEStronglyMeasurable (D n) μ := (hMM n).sub (hVm n)
  have hD0m : AEStronglyMeasurable D0 μ := hM0M.sub hvm
  have hDI (n) := hSubInt (hMM n) (hVm n) (hMI n) (hVI n)
  have hD0I := hSubInt hM0M hvm hM0I hvI
  have hDDiffI (n) := hSubInt (hDm n) hD0m (hDI n) hD0I
  have hDStrong : Tendsto (fun n=>∫ x,‖D n x-D0 x‖^2 ∂μ) atTop (𝓝 0) :=
    actual_L2_subtract_limits μ M V M0 v hMDiffI hVDiffI hDDiffI hMStrong hVStrong
  have hC (z : ℝ) : 0≤slackC z ∧ slackC z≤1 := by
    unfold slackC
    exact ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg z])⟩
  have hCLim : Tendsto (fun n=>slackC (δ n)) atTop (𝓝 (slackC δ0)) := by
    unfold slackC
    exact (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x:=(1:ℝ))).sub (hδ.pow 2))
  exact actual_variable_bounded_product_L2_limit μ (fun n _=>slackC (δ n)) (fun _=>slackC δ0)
    (fun _=>hC _) aestronglyMeasurable_const D0 D (fun n _=>hC _) (fun _=>aestronglyMeasurable_const)
    hD0m hDm hD0I hDI hDDiffI hDStrong (Filter.Eventually.of_forall fun _=>Or.inr hCLim)

#print axioms actual_L2_subtract_limits
#print axioms actual_slack_min_ratio_bounds
#print axioms actual_slack_min_ratio_positive_limit
#print axioms actual_slack_positive_theta_limit
#print axioms actual_weighted_theta_L2_continuity
end
end LiebFiniteSpinSewing
