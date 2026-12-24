import LiebActualPositiveSlackGradients

/-! Off-diagonal continuity of the literal weighted h derivative:
r∇h = -(θ/h) r∇θ. Positive slack bounded away from zero gives a
uniform multiplier; locality handles zero limiting density. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_slack_theta_measurable
    {X : Type*} [MeasurableSpace X] (δ : ℝ) (r s : X→ℝ) (hr : Measurable r) (hs : Measurable s) :
    Measurable (fun x=>slackTheta δ (r x) (s x)) := by
  unfold slackTheta
  exact ((measurable_const.mul (hr.min hs)).div hr).ite (measurableSet_lt measurable_const hr) measurable_const

theorem actual_slack_h_measurable
    {X : Type*} [MeasurableSpace X] (δ : ℝ) (r s : X→ℝ) (hr : Measurable r) (hs : Measurable s) :
    Measurable (fun x=>slackH δ (r x) (s x)) := by
  unfold slackH
  exact Real.continuous_sqrt.measurable.comp (measurable_const.sub ((actual_slack_theta_measurable δ r s hr hs).pow_const 2))

theorem actual_slack_H_normalized_multiplier
    (ε δ r s : ℝ) (hε : 0<ε) (hεδ : ε≤δ) (hδ₁ : δ≤1)
    (hr : 0≤r) (hs : 0≤s) :
    0≤ε*slackTheta δ r s/slackH δ r s ∧ ε*slackTheta δ r s/slackH δ r s≤1 := by
  have h := actual_slack_partition_bounds δ r s (hε.le.trans hεδ) hδ₁ hr hs
  have hh : 0<slackH δ r s := hε.trans_le (hεδ.trans h.2.2.2.2.2.1)
  exact ⟨div_nonneg (mul_nonneg hε.le h.1) hh.le,
    (div_le_iff₀ hh).mpr (by rw [one_mul]; exact
      (mul_le_of_le_one_right hε.le h.2.1).trans (hεδ.trans h.2.2.2.2.2.1))⟩

theorem actual_weighted_h_positive_L2_continuity
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (r s : ℕ→X→ℝ) (r0 s0 : X→ℝ) (δ : ℕ→ℝ) (δ0 ε : ℝ)
    (hε : 0<ε) (hδ : Tendsto δ atTop (𝓝 δ0))
    (hδbd : ∀ n,ε≤δ n ∧ δ n≤1) (hδ0bd : ε≤δ0 ∧ δ0≤1)
    (hr : ∀ n x,0≤r n x) (hs : ∀ n x,0≤s n x) (hr0 : ∀ x,0≤r0 x) (hs0 : ∀ x,0≤s0 x)
    (hrm : ∀ n,Measurable (r n)) (hsm : ∀ n,Measurable (s n))
    (hr0m : Measurable r0) (hs0m : Measurable s0)
    (hPoint : ∀ᵐ x ∂μ,Tendsto (fun n=>r n x) atTop (𝓝 (r0 x)) ∧
      Tendsto (fun n=>s n x) atTop (𝓝 (s0 x)))
    (Dθ : ℕ→X→G) (Dθ0 : X→G)
    (hθM : ∀ n,AEStronglyMeasurable (Dθ n) μ) (hθ0M : AEStronglyMeasurable Dθ0 μ)
    (hθI : ∀ n,Integrable (fun x=>‖Dθ n x‖^2) μ)
    (hθ0I : Integrable (fun x=>‖Dθ0 x‖^2) μ)
    (hθDiff : ∀ n,Integrable (fun x=>‖Dθ n x-Dθ0 x‖^2) μ)
    (hθStrong : Tendsto (fun n=>∫ x,‖Dθ n x-Dθ0 x‖^2 ∂μ) atTop (𝓝 0))
    (hθLocal : ∀ᵐ x ∂μ,r0 x=0→Dθ0 x=0) :
    Tendsto (fun n=>∫ x,‖(-(slackTheta (δ n) (r n x) (s n x)/slackH (δ n) (r n x) (s n x))) • Dθ n x-
      (-(slackTheta δ0 (r0 x) (s0 x)/slackH δ0 (r0 x) (s0 x))) • Dθ0 x‖^2 ∂μ) atTop (𝓝 0) := by
  let B (n : ℕ) (x : X) := ε*slackTheta (δ n) (r n x) (s n x)/slackH (δ n) (r n x) (s n x)
  let b (x : X) := ε*slackTheta δ0 (r0 x) (s0 x)/slackH δ0 (r0 x) (s0 x)
  have hB (n x) := actual_slack_H_normalized_multiplier ε (δ n) (r n x) (s n x) hε (hδbd n).1 (hδbd n).2 (hr n x) (hs n x)
  have hb (x) := actual_slack_H_normalized_multiplier ε δ0 (r0 x) (s0 x) hε hδ0bd.1 hδ0bd.2 (hr0 x) (hs0 x)
  have hBM (n) : AEStronglyMeasurable (B n) μ :=
    ((measurable_const.mul (actual_slack_theta_measurable (δ n) (r n) (s n) (hrm n) (hsm n))).div
      (actual_slack_h_measurable (δ n) (r n) (s n) (hrm n) (hsm n))).aestronglyMeasurable
  have hbM : AEStronglyMeasurable b μ :=
    ((measurable_const.mul (actual_slack_theta_measurable δ0 r0 s0 hr0m hs0m)).div
      (actual_slack_h_measurable δ0 r0 s0 hr0m hs0m)).aestronglyMeasurable
  have hL : ∀ᵐ x ∂μ,Dθ0 x=0 ∨ Tendsto (fun n=>B n x) atTop (𝓝 (b x)) := by
    filter_upwards [hPoint,hθLocal] with x hx hz
    by_cases hzero : r0 x=0
    · exact Or.inl (hz hzero)
    · have hp : 0<r0 x := lt_of_le_of_ne (hr0 x) (Ne.symm hzero)
      have hLim := actual_slack_positive_theta_limit δ (fun n=>r n x) (fun n=>s n x) δ0 (r0 x) (s0 x) hp hδ hx.1 hx.2
      have hh := actual_slack_partition_bounds δ0 (r0 x) (s0 x) (hε.le.trans hδ0bd.1) hδ0bd.2 (hr0 x) (hs0 x)
      have hn : 0<slackH δ0 (r0 x) (s0 x) := hε.trans_le (hδ0bd.1.trans hh.2.2.2.2.2.1)
      exact Or.inr (((tendsto_const_nhds (x:=ε)).mul hLim.1).div hLim.2 hn.ne')
  have hStrong := actual_variable_bounded_product_L2_limit μ B b hb hbM Dθ0 Dθ hB hBM hθ0M hθM
    hθ0I hθI hθDiff hθStrong hL
  have hEq (n) : (fun x=>‖(-(slackTheta (δ n) (r n x) (s n x)/slackH (δ n) (r n x) (s n x))) • Dθ n x-
      (-(slackTheta δ0 (r0 x) (s0 x)/slackH δ0 (r0 x) (s0 x))) • Dθ0 x‖^2)=
        fun x=>((ε⁻¹)^2)*‖B n x • Dθ n x-b x • Dθ0 x‖^2 := by
    funext x
    have hE : (-(slackTheta (δ n) (r n x) (s n x)/slackH (δ n) (r n x) (s n x))) • Dθ n x-
      (-(slackTheta δ0 (r0 x) (s0 x)/slackH δ0 (r0 x) (s0 x))) • Dθ0 x=
        (-ε⁻¹) • (B n x • Dθ n x-b x • Dθ0 x) := by
      rw [smul_sub,smul_smul,smul_smul]
      have h1 : -ε⁻¹*B n x=-(slackTheta (δ n) (r n x) (s n x)/slackH (δ n) (r n x) (s n x)) := by
        unfold B
        rw [mul_div_assoc,←mul_assoc,neg_mul,inv_mul_cancel₀ hε.ne',neg_one_mul]
      have h2 : -ε⁻¹*b x=-(slackTheta δ0 (r0 x) (s0 x)/slackH δ0 (r0 x) (s0 x)) := by
        unfold b
        rw [mul_div_assoc,←mul_assoc,neg_mul,inv_mul_cancel₀ hε.ne',neg_one_mul]
      rw [h1,h2]
    rw [hE,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq]
  have hAll : (fun n=>∫ x,‖(-(slackTheta (δ n) (r n x) (s n x)/slackH (δ n) (r n x) (s n x))) • Dθ n x-
      (-(slackTheta δ0 (r0 x) (s0 x)/slackH δ0 (r0 x) (s0 x))) • Dθ0 x‖^2 ∂μ)=
        fun n=>((ε⁻¹)^2)*(∫ x,‖B n x • Dθ n x-b x • Dθ0 x‖^2 ∂μ) := by
    funext n
    rw [hEq n,integral_const_mul]
  rw [hAll]
  simpa only [mul_zero] using (tendsto_const_nhds (x:=((ε⁻¹)^2))).mul hStrong

#print axioms actual_slack_theta_measurable
#print axioms actual_slack_h_measurable
#print axioms actual_slack_H_normalized_multiplier
#print axioms actual_weighted_h_positive_L2_continuity
end
end LiebFiniteSpinSewing
