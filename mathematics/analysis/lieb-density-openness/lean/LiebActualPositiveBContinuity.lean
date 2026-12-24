import LiebActualPositiveHContinuity

/-! The two literal coefficients in the positive-slack b gradient,
s/b and c² min(r,s)/b, are uniformly bounded when δ stays positive.
Strong convergence holds by actual bounded multiplier locality. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_slack_b_measurable
    {X : Type*} [MeasurableSpace X] (δ : ℝ) (r s : X→ℝ) (hr : Measurable r) (hs : Measurable s) :
    Measurable (fun x=>slackB δ (r x) (s x)) := by
  unfold slackB
  exact Real.continuous_sqrt.measurable.comp ((hs.pow_const 2).sub (measurable_const.mul ((hr.min hs).pow_const 2)))

theorem actual_slack_b_positive_coefficients
    (ε δ r s : ℝ) (hε : 0<ε) (hεδ : ε≤δ) (hδ₁ : δ≤1)
    (hr : 0≤r) (hs : 0≤s) :
    0≤ε*s/slackB δ r s ∧ ε*s/slackB δ r s≤1 ∧
    0≤ε*(slackC δ)^2*min r s/slackB δ r s ∧
      ε*(slackC δ)^2*min r s/slackB δ r s≤1 := by
  by_cases hz : s=0
  · simp [hz,min_eq_right hr]
  · have hs' : 0<s := lt_of_le_of_ne hs (Ne.symm hz)
    have h := actual_slack_partition_bounds δ r s (hε.le.trans hεδ) hδ₁ hr hs
    have hb : 0<slackB δ r s := (mul_pos (hε.trans_le hεδ) hs').trans_le h.2.2.2.2.2.2.1
    have hC : (slackC δ)^2≤1 := by
      have hδ0 : 0≤δ := hε.le.trans hεδ
      have hδ2 : δ^2≤1 := by nlinarith [mul_nonneg hδ0 (sub_nonneg.mpr hδ₁)]
      unfold slackC
      rw [Real.sq_sqrt (sub_nonneg.mpr hδ2)]
      nlinarith
    have hES : ε*s≤slackB δ r s := (mul_le_mul_of_nonneg_right hεδ hs).trans h.2.2.2.2.2.2.1
    have hEM : ε*(slackC δ)^2*min r s≤ε*s := by
      have h1 : (slackC δ)^2*min r s≤min r s := mul_le_of_le_one_left (le_min hr hs) hC
      nlinarith only [mul_le_mul_of_nonneg_left (h1.trans (min_le_right r s)) hε.le]
    exact ⟨div_nonneg (mul_nonneg hε.le hs) hb.le,
      (div_le_iff₀ hb).mpr (by simpa only [one_mul] using hES),
      div_nonneg (mul_nonneg (mul_nonneg hε.le (sq_nonneg _)) (le_min hr hs)) hb.le,
      (div_le_iff₀ hb).mpr (by simpa only [one_mul] using hEM.trans hES)⟩

theorem actual_slack_b_positive_coefficients_limit
    (ε : ℝ) (δ r s : ℕ→ℝ) (δ0 r0 s0 : ℝ)
    (hε : 0<ε) (hεδ : ε≤δ0) (hδ₁ : δ0≤1) (hr0 : 0≤r0) (hs0 : 0<s0)
    (hδ : Tendsto δ atTop (𝓝 δ0)) (hr : Tendsto r atTop (𝓝 r0)) (hs : Tendsto s atTop (𝓝 s0)) :
    Tendsto (fun n=>ε*s n/slackB (δ n) (r n) (s n)) atTop (𝓝 (ε*s0/slackB δ0 r0 s0)) ∧
    Tendsto (fun n=>ε*(slackC (δ n))^2*min (r n) (s n)/slackB (δ n) (r n) (s n))
      atTop (𝓝 (ε*(slackC δ0)^2*min r0 s0/slackB δ0 r0 s0)) := by
  have hC : Tendsto (fun n=>slackC (δ n)) atTop (𝓝 (slackC δ0)) := by
    unfold slackC
    exact (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x:=(1:ℝ))).sub (hδ.pow 2))
  have hM := hr.min hs
  have hB : Tendsto (fun n=>slackB (δ n) (r n) (s n)) atTop (𝓝 (slackB δ0 r0 s0)) := by
    unfold slackB
    exact (Real.continuous_sqrt.tendsto _).comp ((hs.pow 2).sub ((hC.pow 2).mul (hM.pow 2)))
  have hh := actual_slack_partition_bounds δ0 r0 s0 (hε.le.trans hεδ) hδ₁ hr0 hs0.le
  have hb : 0<slackB δ0 r0 s0 := (mul_pos (hε.trans_le hεδ) hs0).trans_le hh.2.2.2.2.2.2.1
  exact ⟨((tendsto_const_nhds (x:=ε)).mul hs).div hB hb.ne',
    (((tendsto_const_nhds (x:=ε)).mul (hC.pow 2)).mul hM).div hB hb.ne'⟩

theorem actual_L2_sq_bounded_smul_integrable
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (b : X→ℝ) (V : X→G)
    (hb : ∀ x,0≤b x ∧ b x≤1) (hbm : AEStronglyMeasurable b μ) (hVm : AEStronglyMeasurable V μ)
    (hI : Integrable (fun x=>‖V x‖^2) μ) :
    Integrable (fun x=>‖b x • V x‖^2) μ := by
  apply hI.mono' ((hbm.smul hVm).norm.pow 2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change ‖b x • V x‖^2≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb x).1]
  exact (sq_le_sq₀ (mul_nonneg (hb x).1 (norm_nonneg _)) (norm_nonneg _)).mpr
    (mul_le_of_le_one_left (norm_nonneg _) (hb x).2)

theorem actual_L2_sq_sub_integrable
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    (μ : Measure X) (A B : X→G) (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ)
    (hAI : Integrable (fun x=>‖A x‖^2) μ) (hBI : Integrable (fun x=>‖B x‖^2) μ) :
    Integrable (fun x=>‖A x-B x‖^2) μ := by
  apply ((hAI.const_mul 2).add (hBI.const_mul 2)).mono' ((hA.sub hB).norm.pow 2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_sub_le (A x) (B x))
  change ‖A x-B x‖^2≤2*‖A x‖^2+2*‖B x‖^2
  nlinarith only [h,sq_nonneg (‖A x‖-‖B x‖)]

theorem actual_positive_B_gradient_L2_continuity
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (r s : ℕ→X→ℝ) (r0 s0 : X→ℝ) (δ : ℕ→ℝ) (δ0 ε : ℝ)
    (hε : 0<ε) (hδ : Tendsto δ atTop (𝓝 δ0))
    (hδbd : ∀ n,ε≤δ n ∧ δ n≤1) (hδ0bd : ε≤δ0 ∧ δ0≤1)
    (hr : ∀ n x,0≤r n x) (hs : ∀ n x,0≤s n x) (hr0 : ∀ x,0≤r0 x) (hs0 : ∀ x,0≤s0 x)
    (hrm : ∀ n,Measurable (r n)) (hsm : ∀ n,Measurable (s n))
    (hr0m : Measurable r0) (hs0m : Measurable s0)
    (hPoint : ∀ᵐ x ∂μ,Tendsto (fun n=>r n x) atTop (𝓝 (r0 x)) ∧
      Tendsto (fun n=>s n x) atTop (𝓝 (s0 x)))
    (S M : ℕ→X→G) (S0 M0 : X→G)
    (hSM : ∀ n,AEStronglyMeasurable (S n) μ) (hS0M : AEStronglyMeasurable S0 μ)
    (hMM : ∀ n,AEStronglyMeasurable (M n) μ) (hM0M : AEStronglyMeasurable M0 μ)
    (hSI : ∀ n,Integrable (fun x=>‖S n x‖^2) μ) (hS0I : Integrable (fun x=>‖S0 x‖^2) μ)
    (hMI : ∀ n,Integrable (fun x=>‖M n x‖^2) μ) (hM0I : Integrable (fun x=>‖M0 x‖^2) μ)
    (hSDiff : ∀ n,Integrable (fun x=>‖S n x-S0 x‖^2) μ)
    (hMDiff : ∀ n,Integrable (fun x=>‖M n x-M0 x‖^2) μ)
    (hSS : Tendsto (fun n=>∫ x,‖S n x-S0 x‖^2 ∂μ) atTop (𝓝 0))
    (hMS : Tendsto (fun n=>∫ x,‖M n x-M0 x‖^2 ∂μ) atTop (𝓝 0))
    (hLocal : ∀ᵐ x ∂μ,s0 x=0→S0 x=0 ∧ M0 x=0) :
    let D (n : ℕ) (x : X) := (s n x/slackB (δ n) (r n x) (s n x)) • S n x-
      ((slackC (δ n))^2*min (r n x) (s n x)/slackB (δ n) (r n x) (s n x)) • M n x
    let D0 (x : X) := (s0 x/slackB δ0 (r0 x) (s0 x)) • S0 x-
      ((slackC δ0)^2*min (r0 x) (s0 x)/slackB δ0 (r0 x) (s0 x)) • M0 x
    Tendsto (fun n=>∫ x,‖D n x-D0 x‖^2 ∂μ) atTop (𝓝 0) := by
  let A (n : ℕ) (x : X) := ε*s n x/slackB (δ n) (r n x) (s n x)
  let B (n : ℕ) (x : X) := ε*(slackC (δ n))^2*min (r n x) (s n x)/slackB (δ n) (r n x) (s n x)
  let a (x : X) := ε*s0 x/slackB δ0 (r0 x) (s0 x)
  let b (x : X) := ε*(slackC δ0)^2*min (r0 x) (s0 x)/slackB δ0 (r0 x) (s0 x)
  let V (n : ℕ) (x : X) := A n x • S n x
  let W (n : ℕ) (x : X) := B n x • M n x
  let v (x : X) := a x • S0 x
  let w (x : X) := b x • M0 x
  have hAB (n x) := actual_slack_b_positive_coefficients ε (δ n) (r n x) (s n x) hε
    (hδbd n).1 (hδbd n).2 (hr n x) (hs n x)
  have hab (x) := actual_slack_b_positive_coefficients ε δ0 (r0 x) (s0 x) hε hδ0bd.1 hδ0bd.2 (hr0 x) (hs0 x)
  have hA (n x) : 0≤A n x ∧ A n x≤1 := ⟨(hAB n x).1,(hAB n x).2.1⟩
  have hB (n x) : 0≤B n x ∧ B n x≤1 := (hAB n x).2.2
  have ha (x) : 0≤a x ∧ a x≤1 := ⟨(hab x).1,(hab x).2.1⟩
  have hb (x) : 0≤b x ∧ b x≤1 := (hab x).2.2
  have hAm (n) : AEStronglyMeasurable (A n) μ :=
    ((measurable_const.mul (hsm n)).div (actual_slack_b_measurable (δ n) (r n) (s n) (hrm n) (hsm n))).aestronglyMeasurable
  have hBm (n) : AEStronglyMeasurable (B n) μ :=
    ((measurable_const.mul ((hrm n).min (hsm n))).div (actual_slack_b_measurable (δ n) (r n) (s n) (hrm n) (hsm n))).aestronglyMeasurable
  have ham : AEStronglyMeasurable a μ :=
    ((measurable_const.mul hs0m).div (actual_slack_b_measurable δ0 r0 s0 hr0m hs0m)).aestronglyMeasurable
  have hbm : AEStronglyMeasurable b μ :=
    ((measurable_const.mul (hr0m.min hs0m)).div (actual_slack_b_measurable δ0 r0 s0 hr0m hs0m)).aestronglyMeasurable
  have hLim : ∀ᵐ x ∂μ,
      (S0 x=0 ∨ Tendsto (fun n=>A n x) atTop (𝓝 (a x))) ∧
      (M0 x=0 ∨ Tendsto (fun n=>B n x) atTop (𝓝 (b x))) := by
    filter_upwards [hPoint,hLocal] with x hx hz
    by_cases hzero : s0 x=0
    · exact ⟨Or.inl (hz hzero).1,Or.inl (hz hzero).2⟩
    · have h := actual_slack_b_positive_coefficients_limit ε δ (fun n=>r n x) (fun n=>s n x)
        δ0 (r0 x) (s0 x) hε hδ0bd.1 hδ0bd.2 (hr0 x) (lt_of_le_of_ne (hs0 x) (Ne.symm hzero)) hδ hx.1 hx.2
      exact ⟨Or.inr h.1,Or.inr h.2⟩
  have hVS := actual_variable_bounded_product_L2_limit μ A a ha ham S0 S hA hAm hS0M hSM hS0I hSI hSDiff hSS (hLim.mono fun x h=>h.1)
  have hWS := actual_variable_bounded_product_L2_limit μ B b hb hbm M0 M hB hBm hM0M hMM hM0I hMI hMDiff hMS (hLim.mono fun x h=>h.2)
  have hVm (n) : AEStronglyMeasurable (V n) μ := (hAm n).smul (hSM n)
  have hWm (n) : AEStronglyMeasurable (W n) μ := (hBm n).smul (hMM n)
  have hvm : AEStronglyMeasurable v μ := ham.smul hS0M
  have hwm : AEStronglyMeasurable w μ := hbm.smul hM0M
  have hVI (n) := actual_L2_sq_bounded_smul_integrable μ (A n) (S n) (hA n) (hAm n) (hSM n) (hSI n)
  have hWI (n) := actual_L2_sq_bounded_smul_integrable μ (B n) (M n) (hB n) (hBm n) (hMM n) (hMI n)
  have hvI := actual_L2_sq_bounded_smul_integrable μ a S0 ha ham hS0M hS0I
  have hwI := actual_L2_sq_bounded_smul_integrable μ b M0 hb hbm hM0M hM0I
  have hVDiff (n) := actual_L2_sq_sub_integrable μ (V n) v (hVm n) hvm (hVI n) hvI
  have hWDiff (n) := actual_L2_sq_sub_integrable μ (W n) w (hWm n) hwm (hWI n) hwI
  have hSubI (n) := actual_L2_sq_sub_integrable μ (V n) (W n) (hVm n) (hWm n) (hVI n) (hWI n)
  have hsI := actual_L2_sq_sub_integrable μ v w hvm hwm hvI hwI
  have hSubDiff (n) := actual_L2_sq_sub_integrable μ (fun x=>V n x-W n x) (fun x=>v x-w x)
    ((hVm n).sub (hWm n)) (hvm.sub hwm) (hSubI n) hsI
  have hSub := actual_L2_subtract_limits μ V W v w hVDiff hWDiff hSubDiff hVS hWS
  dsimp only
  have hEq (n) (x) :
      (s n x/slackB (δ n) (r n x) (s n x)) • S n x-
        ((slackC (δ n))^2*min (r n x) (s n x)/slackB (δ n) (r n x) (s n x)) • M n x =
      ε⁻¹ • (V n x-W n x) := by
    unfold V W A B
    rw [smul_sub,smul_smul,smul_smul]
    have h1 : ε⁻¹*(ε*s n x/slackB (δ n) (r n x) (s n x))=s n x/slackB (δ n) (r n x) (s n x) := by
      rw [mul_div_assoc,←mul_assoc,inv_mul_cancel₀ hε.ne',one_mul]
    have h2 : ε⁻¹*(ε*(slackC (δ n))^2*min (r n x) (s n x)/slackB (δ n) (r n x) (s n x))=
       (slackC (δ n))^2*min (r n x) (s n x)/slackB (δ n) (r n x) (s n x) := by
      rw [mul_div_assoc,←mul_assoc,←mul_assoc,inv_mul_cancel₀ hε.ne',one_mul]
      ring
    rw [h1,h2]
  have hEq0 (x) :
      (s0 x/slackB δ0 (r0 x) (s0 x)) • S0 x-
        ((slackC δ0)^2*min (r0 x) (s0 x)/slackB δ0 (r0 x) (s0 x)) • M0 x =
      ε⁻¹ • (v x-w x) := by
    unfold v w a b
    rw [smul_sub,smul_smul,smul_smul]
    have h1 : ε⁻¹*(ε*s0 x/slackB δ0 (r0 x) (s0 x))=s0 x/slackB δ0 (r0 x) (s0 x) := by
      rw [mul_div_assoc,←mul_assoc,inv_mul_cancel₀ hε.ne',one_mul]
    have h2 : ε⁻¹*(ε*(slackC δ0)^2*min (r0 x) (s0 x)/slackB δ0 (r0 x) (s0 x))=
       (slackC δ0)^2*min (r0 x) (s0 x)/slackB δ0 (r0 x) (s0 x) := by
      rw [mul_div_assoc,←mul_assoc,←mul_assoc,inv_mul_cancel₀ hε.ne',one_mul]
      ring
    rw [h1,h2]
  simp_rw [hEq,hEq0,←smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
  simpa only [mul_zero] using (tendsto_const_nhds (x:=((ε⁻¹)^2))).mul hSub

#print axioms actual_slack_b_measurable
#print axioms actual_slack_b_positive_coefficients
#print axioms actual_slack_b_positive_coefficients_limit
#print axioms actual_L2_sq_bounded_smul_integrable
#print axioms actual_L2_sq_sub_integrable
#print axioms actual_positive_B_gradient_L2_continuity
end
end LiebFiniteSpinSewing
