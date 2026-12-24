import LiebActualWeightedSlackDerivatives

/-! Exact derivative of the residual b and the decisive vanishing
coefficient on s>r in Lemma 4. This is the pointwise analytic
estimate that avoids differentiating a square-root singularity. -/

open Set Filter MeasureTheory
open scoped Topology

namespace LiebFiniteSpinSewing
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_slack_B_derivative
    (r s : E→ℝ) (S M : E→L[ℝ]ℝ) (x : E) (δ : ℝ)
    (hδ : 0<δ) (hδ₁ : δ≤1) (hr : 0≤r x) (hs : 0<s x)
    (hS : HasFDerivAt s S x) (hM : HasFDerivAt (fun y=>min (r y) (s y)) M x) :
    let c := slackC δ
    let b := slackB δ (r x) (s x)
    HasFDerivAt (fun y=>slackB δ (r y) (s y))
      ((s x/b) • S-((c^2*min (r x) (s x))/b) • M) x := by
  let c := slackC δ
  let b := slackB δ (r x) (s x)
  have hPart := actual_slack_partition_bounds δ (r x) (s x) hδ.le hδ₁ hr hs.le
  have hb : 0<b := (mul_pos hδ hs).trans_le hPart.2.2.2.2.2.2.1
  have hbRad : 0≤(s x)^2-c^2*(min (r x) (s x))^2 := by
    by_contra! h
    have hb0 : b=0 := Real.sqrt_eq_zero_of_nonpos h.le
    exact hb.ne' hb0
  have hbNe : (s x)^2-c^2*(min (r x) (s x))^2≠0 := by
    by_contra! h
    have hb0 : b=0 := by dsimp [b,slackB,c] at h ⊢; rw [h,Real.sqrt_zero]
    exact hb.ne' hb0
  have hRaw := ((hS.pow 2).sub ((hM.pow 2).const_mul (c^2))).sqrt hbNe
  apply hRaw.congr_fderiv
  ext v
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,Nat.reduceSub,pow_one,nsmul_eq_mul]
  change (1/(2*b)) * (2*s x*S v-c^2*(2*min (r x) (s x)*M v)) =
    (s x/b)*S v-(c^2*min (r x) (s x)/b)*M v
  field_simp [hb.ne'] <;> ring

theorem actual_slack_B_gradient_multiplier_bounds
    (δ r s : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1) (hr : 0≤r) (hs : r<s) :
    let c := slackC δ
    let b := slackB δ r s
    let α := (s-c^2*r)/b
    0< b ∧ s/b≤1/δ ∧ 0≤α ∧ α≤1 ∧
      α≤Real.sqrt ((s-r)/s)+δ := by
  let c := slackC δ
  let b := slackB δ r s
  let α := (s-c^2*r)/b
  have hs₀ : 0<s := hr.trans_lt hs
  have hδSq : δ^2≤1 := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
  have hcSq : c^2=1-δ^2 := Real.sq_sqrt (sub_nonneg.mpr hδSq)
  have hPart := actual_slack_partition_bounds δ r s hδ.le hδ₁ hr hs₀.le
  have hb : 0<b := (mul_pos hδ hs₀).trans_le hPart.2.2.2.2.2.2.1
  have hbSq : b^2=s^2-c^2*r^2 := by
    have h := hPart.2.2.2.2.2.2.2.2
    have hθ : slackTheta δ r s*r=c*r := by
      by_cases hr₀ : 0<r
      · simp only [slackTheta,if_pos hr₀,min_eq_left hs.le]
        change slackC δ*r/r*r=c*r
        rw [mul_div_cancel_right₀ _ hr₀.ne']
      · have hz : r=0 := le_antisymm (le_of_not_gt hr₀) hr
        simp [hz]
    rw [←mul_pow,hθ,mul_pow] at h
    linarith only [h]
  have hRatio : s/b≤1/δ := (div_le_div_iff₀ hb hδ).mpr (by simpa only [one_mul,mul_one,mul_comm] using hPart.2.2.2.2.2.2.1)
  have hcSq₁ : c^2≤1 := by linarith only [hcSq,sq_nonneg δ]
  have hNum : 0≤s-c^2*r := by nlinarith only [hs,mul_nonneg hr (sub_nonneg.mpr hcSq₁)]
  have hα₀ : 0≤α := div_nonneg hNum hb.le
  have hα₁ : α≤1 := by
    apply (div_le_iff₀ hb).mpr
    rw [one_mul]
    apply (sq_le_sq₀ hNum hb.le).mp
    have hFactor : 0≤2*s-(1+c^2)*r := by
      nlinarith only [hs,mul_nonneg hr (sub_nonneg.mpr hcSq₁)]
    have hNonNeg := mul_nonneg (mul_nonneg (sq_nonneg c) hr) hFactor
    have he : b^2-(s-c^2*r)^2 = c^2*r*(2*s-(1+c^2)*r) := by rw [hbSq]; ring
    linarith only [he,hNonNeg]
  have hBLower : s*(s-r)≤b^2 := by
    rw [hbSq]
    have hrSq : r^2≤s*r := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hs.le hr
    have hcR : c^2*r^2≤r^2 := mul_le_of_le_one_left (sq_nonneg _) hcSq₁
    nlinarith only [hrSq,hcR]
  have hΔ : 0≤s-r := sub_nonneg.mpr hs.le
  have hFracNN : 0≤(s-r)/s := div_nonneg hΔ hs₀.le
  have hA : (s-r)/b≤Real.sqrt ((s-r)/s) := by
    apply (div_le_iff₀ hb).mpr
    apply (sq_le_sq₀ hΔ (mul_nonneg (Real.sqrt_nonneg _) hb.le)).mp
    rw [mul_pow,Real.sq_sqrt hFracNN]
    calc
      _ = ((s-r)/s)*(s*(s-r)) := by field_simp [hs₀.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBLower hFracNN
  have hD : δ^2*r/b≤δ := by
    apply (div_le_iff₀ hb).mpr
    have hδr : δ*r≤b := (mul_le_mul_of_nonneg_left hs.le hδ.le).trans hPart.2.2.2.2.2.2.1
    nlinarith only [mul_le_mul_of_nonneg_left hδr hδ.le]
  have hSum : α=(s-r)/b+δ^2*r/b := by
    dsimp [α]; rw [hcSq]; ring
  exact ⟨hb,hRatio,hα₀,hα₁,by
    change α≤_
    rw [hSum]
    exact add_le_add hA hD⟩

theorem actual_slack_B_gradient_norm_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (δ r s : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1) (hr : 0≤r) (hs : r<s)
    (R S : G) :
    let c := slackC δ
    let b := slackB δ r s
    ‖(s/b) • (S-R)+((s-c^2*r)/b) • R‖ ≤
      ‖S-R‖/δ+min 1 (Real.sqrt ((s-r)/s)+δ)*‖R‖ := by
  let c := slackC δ
  let b := slackB δ r s
  let α := (s-c^2*r)/b
  obtain ⟨hb,hRatio,hα₀,hα₁,hα₂⟩ := actual_slack_B_gradient_multiplier_bounds δ r s hδ hδ₁ hr hs
  have hs₀ : 0<s := hr.trans_lt hs
  change ‖(s/b) • (S-R)+α • R‖≤_
  calc
    _ ≤ ‖(s/b) • (S-R)‖+‖α • R‖ := norm_add_le _ _
    _ = (s/b)*‖S-R‖+α*‖R‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs₀.le hb.le),abs_of_nonneg hα₀]
    _ ≤ (1/δ)*‖S-R‖+min 1 (Real.sqrt ((s-r)/s)+δ)*‖R‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hRatio (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_min hα₁ hα₂) (norm_nonneg _))
    _ = _ := by ring

#print axioms actual_slack_B_derivative
#print axioms actual_slack_B_gradient_multiplier_bounds
#print axioms actual_slack_B_gradient_norm_bound

end
end LiebFiniteSpinSewing
