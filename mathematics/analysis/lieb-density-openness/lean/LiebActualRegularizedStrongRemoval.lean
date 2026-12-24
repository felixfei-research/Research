import LiebActualRegularizedSlack

/-! Actual strong L² removal of the regularization in the weighted
Lemma 4 derivatives. At r=0 the supplied Sobolev locality is sufficient;
no pointwise continuity of the ratio at a node is assumed. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_fixed_bounded_multiplier_L2
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (B : ℕ→X→ℝ) (b : X→ℝ) (V : X→G)
    (hb : ∀ x,0≤b x ∧ b x≤1) (hB : ∀ n x,0≤B n x ∧ B n x≤1)
    (hbm : AEStronglyMeasurable b μ) (hBm : ∀ n,AEStronglyMeasurable (B n) μ)
    (hVm : AEStronglyMeasurable V μ) (hVI : Integrable (fun x=>‖V x‖^2) μ)
    (hL : ∀ᵐ x ∂μ,V x=0 ∨ Tendsto (fun n=>B n x) atTop (𝓝 (b x))) :
    Tendsto (fun n=>∫ x,‖B n x • V x-b x • V x‖^2 ∂μ) atTop (𝓝 0) := by
  have hD : ∀ n : ℕ,Integrable (fun x=>‖V x-V x‖^2) μ := by
    simp
  have hS : Tendsto (fun _ : ℕ=>∫ x,‖V x-V x‖^2 ∂μ) atTop (𝓝 0) := by simp
  exact actual_variable_bounded_product_L2_limit μ B b hb hbm V (fun _=>V) hB hBm hVm (fun _=>hVm)
    hVI (fun _=>hVI) hD hS hL

theorem actual_regularized_weighted_theta_strong
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (r s : X→ℝ) (δ : ℝ) (ε : ℕ→ℝ)
    (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x) (hrm : Measurable r) (hsm : Measurable s)
    (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0))
    (R M : X→G) (hRm : AEStronglyMeasurable R μ) (hMm : AEStronglyMeasurable M μ)
    (hRI : Integrable (fun x=>‖R x‖^2) μ) (hMI : Integrable (fun x=>‖M x‖^2) μ)
    (hLocality : ∀ᵐ x ∂μ,r x=0→R x=0 ∧ M x=0) :
    let Dε (n : ℕ) (x : X) := slackC δ • (regularizedRatioA (ε n) (r x) • M x-
      regularizedRatioB (ε n) (r x) (s x) • R x)
    let D (x : X) := slackC δ • (M x-slackMinRatio (r x) (s x) • R x)
    Tendsto (fun n=>∫ x,‖Dε n x-D x‖^2 ∂μ) atTop (𝓝 0) := by
  let A (n : ℕ) (x : X) := regularizedRatioA (ε n) (r x)
  let B (n : ℕ) (x : X) := regularizedRatioB (ε n) (r x) (s x)
  let b (x : X) := slackMinRatio (r x) (s x)
  let U (n : ℕ) (x : X) := A n x • M x
  let V (n : ℕ) (x : X) := B n x • R x
  let v (x : X) := b x • R x
  have hA (n x) : 0≤A n x ∧ A n x≤1 := by
    have h := actual_regularized_ratio_bounds (ε n) (r x) (s x) (hε n) (hr x) (hs x)
    exact ⟨h.1,h.2.1⟩
  have hB (n x) : 0≤B n x ∧ B n x≤1 :=
    (actual_regularized_ratio_bounds (ε n) (r x) (s x) (hε n) (hr x) (hs x)).2.2
  have hb (x) := actual_slack_min_ratio_bounds (r x) (s x) (hr x) (hs x)
  have hAm (n) : AEStronglyMeasurable (A n) μ :=
    (hrm.div (hrm.add measurable_const)).aestronglyMeasurable
  have hBm (n) : AEStronglyMeasurable (B n) μ :=
    ((hrm.mul (hrm.min hsm)).div ((hrm.add measurable_const).pow_const 2)).aestronglyMeasurable
  have hbm : AEStronglyMeasurable b μ :=
    ((((hrm.min hsm).div hrm).ite (measurableSet_lt measurable_const hrm) measurable_const)).aestronglyMeasurable
  have hAL : ∀ᵐ x ∂μ,M x=0 ∨ Tendsto (fun n=>A n x) atTop (𝓝 1) := by
    filter_upwards [hLocality] with x hx
    by_cases hz : r x=0
    · exact Or.inl (hx hz).2
    · exact Or.inr (actual_regularized_slack_positive_limits δ ε (r x) (s x)
        (lt_of_le_of_ne (hr x) (Ne.symm hz)) hεL).2.2.1
  have hBL : ∀ᵐ x ∂μ,R x=0 ∨ Tendsto (fun n=>B n x) atTop (𝓝 (b x)) := by
    filter_upwards [hLocality] with x hx
    by_cases hz : r x=0
    · exact Or.inl (hx hz).1
    · exact Or.inr (actual_regularized_slack_positive_limits δ ε (r x) (s x)
        (lt_of_le_of_ne (hr x) (Ne.symm hz)) hεL).2.2.2
  have hUS : Tendsto (fun n=>∫ x,‖U n x-M x‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [one_smul] using actual_fixed_bounded_multiplier_L2 μ A (fun _=>1) M
      (fun _=>⟨zero_le_one,le_rfl⟩) hA aestronglyMeasurable_const hAm hMm hMI hAL
  have hVS := actual_fixed_bounded_multiplier_L2 μ B b R hb hB hbm hBm hRm hRI hBL
  have hUm (n) : AEStronglyMeasurable (U n) μ := (hAm n).smul hMm
  have hVm (n) : AEStronglyMeasurable (V n) μ := (hBm n).smul hRm
  have hvm : AEStronglyMeasurable v μ := hbm.smul hRm
  have hUI (n) := actual_L2_sq_bounded_smul_integrable μ (A n) M (hA n) (hAm n) hMm hMI
  have hVI (n) := actual_L2_sq_bounded_smul_integrable μ (B n) R (hB n) (hBm n) hRm hRI
  have hvI := actual_L2_sq_bounded_smul_integrable μ b R hb hbm hRm hRI
  have hUD (n) := actual_L2_sq_sub_integrable μ (U n) M (hUm n) hMm (hUI n) hMI
  have hVD (n) := actual_L2_sq_sub_integrable μ (V n) v (hVm n) hvm (hVI n) hvI
  have hSD (n) := actual_L2_sq_sub_integrable μ (fun x=>U n x-V n x) (fun x=>M x-v x)
    ((hUm n).sub (hVm n)) (hMm.sub hvm)
    (actual_L2_sq_sub_integrable μ (U n) (V n) (hUm n) (hVm n) (hUI n) (hVI n))
    (actual_L2_sq_sub_integrable μ M v hMm hvm hMI hvI)
  have hStrong := actual_L2_subtract_limits μ U V M v hUD hVD hSD hUS hVS
  change Tendsto (fun n=>∫ x,‖slackC δ • (U n x-V n x)-slackC δ • (M x-v x)‖^2 ∂μ) atTop (𝓝 0)
  have hEq (n : ℕ) : (∫ x,‖slackC δ • (U n x-V n x)-slackC δ • (M x-v x)‖^2 ∂μ)=
      (slackC δ)^2*(∫ x,‖(U n x-V n x)-(M x-v x)‖^2 ∂μ) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp_rw [hEq]
  simpa only [mul_zero] using (tendsto_const_nhds (x:=(slackC δ)^2)).mul hStrong

#print axioms actual_fixed_bounded_multiplier_L2
#print axioms actual_regularized_weighted_theta_strong
end
end LiebFiniteSpinSewing

