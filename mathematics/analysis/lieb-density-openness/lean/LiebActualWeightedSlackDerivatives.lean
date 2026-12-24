import LiebActualSlackMassRate
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Exact differentiation and weighted gradient inequalities of the
original slack partition at positive fibres. Sobolev locality and
weak product-rule approximation are separate from these literal
pointwise differential identities. -/

open Set Filter MeasureTheory
open scoped Topology

namespace LiebFiniteSpinSewing
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_slack_theta_h_derivatives
    (r s : E→ℝ) (R M : E→L[ℝ]ℝ) (x : E) (δ : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1)
    (hr : 0<r x) (hs : 0≤s x)
    (hR : HasFDerivAt r R x)
    (hM : HasFDerivAt (fun y=>min (r y) (s y)) M x) :
    let c := slackC δ
    let a := slackTheta δ (r x) (s x)
    let h := slackH δ (r x) (s x)
    let Θ := (c/r x) • (M-(min (r x) (s x)/r x) • R)
    HasFDerivAt (fun y=>slackTheta δ (r y) (s y)) Θ x ∧
    HasFDerivAt (fun y=>slackH δ (r y) (s y)) (-(a/h) • Θ) x := by
  let c := slackC δ
  let a := slackTheta δ (r x) (s x)
  let h := slackH δ (r x) (s x)
  let Θ := (c/r x) • (M-(min (r x) (s x)/r x) • R)
  have hi : HasFDerivAt (fun y=>(r y)⁻¹) (-(r x^2)⁻¹ • R) x :=
    (hasDerivAt_inv hr.ne').comp_hasFDerivAt x hR
  have hRaw := (hM.mul hi).const_mul c
  have hQuot : HasFDerivAt (fun y=>c*min (r y) (s y)/r y) Θ x := by
    convert hRaw using 1
    · funext y
      change c*min (r y) (s y)/r y=c*(min (r y) (s y)*(r y)⁻¹)
      rw [div_eq_mul_inv,mul_assoc]
    · ext v
      simp [Θ,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply]
      field_simp [hr.ne'] <;> ring
  have hNear : ∀ᶠ y in 𝓝 x,0<r y := hR.continuousAt.eventually (Ioi_mem_nhds hr)
  have hΘ : HasFDerivAt (fun y=>slackTheta δ (r y) (s y)) Θ x := by
    apply hQuot.congr_of_eventuallyEq
    filter_upwards [hNear] with y hy
    simp [slackTheta,hy,c]
  have hPart := actual_slack_partition_bounds δ (r x) (s x) hδ.le hδ₁ hr.le hs
  have hh : 0<h := hδ.trans_le hPart.2.2.2.2.2.1
  have hRad : 1-a^2=h^2 := by linarith only [hPart.2.2.2.2.1]
  have hRadNe : 1-a^2≠0 := by rw [hRad]; exact (sq_pos_of_pos hh).ne'
  have hRawH := ((hΘ.pow 2).const_sub 1).sqrt hRadNe
  refine ⟨hΘ,hRawH.congr_fderiv ?_⟩
  ext v
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,Nat.reduceSub,pow_one,nsmul_eq_mul]
  change (1/(2*h))*(-((2:ℝ)*a*Θ v))=(-(a/h))*Θ v
  field_simp [hh.ne'] <;> ring

theorem actual_weighted_theta_gradient_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (δ r s : ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1) (hr : 0<r) (hs : 0≤s)
    (R M : G) :
    let c := slackC δ
    let Θ := (c/r) • (M-(min r s/r) • R)
    r*‖Θ‖≤‖M-R‖+(max (r-s) 0/r)*‖R‖ := by
  let c := slackC δ
  let q := min r s/r
  let Θ := (c/r) • (M-q • R)
  have hc : 0≤c := Real.sqrt_nonneg _
  have hδSq : δ^2≤1 := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
  have hcSq : c^2=1-δ^2 := Real.sq_sqrt (sub_nonneg.mpr hδSq)
  have hc₁ : c≤1 := by nlinarith [sq_nonneg (c-1),sq_nonneg δ]
  have hq : 0≤q := div_nonneg (le_min hr.le hs) hr.le
  have hq₁ : q≤1 := (div_le_iff₀ hr).mpr (by simpa using min_le_left r s)
  have hLoss : 1-q=max (r-s) 0/r := by
    dsimp [q]
    rcases le_or_gt r s with h|h
    · rw [min_eq_left h,div_self hr.ne',sub_self,max_eq_right (sub_nonpos.mpr h),zero_div]
    · rw [min_eq_right h.le,max_eq_left (sub_nonneg.mpr h.le)]
      field_simp [hr.ne']
  have hVec : M-q • R=(M-R)+(1-q) • R := by
    rw [sub_smul,one_smul]; abel
  have hN : ‖M-q • R‖≤‖M-R‖+(1-q)*‖R‖ := by
    rw [hVec]
    have h := norm_add_le (M-R) ((1-q) • R)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hq₁)] at h
    exact h
  have hWeighted : r*‖Θ‖=c*‖M-q • R‖ := by
    dsimp [Θ]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hc hr.le)]
    field_simp [hr.ne']
  change r*‖Θ‖≤_
  rw [hWeighted,←hLoss]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc₁).trans hN

theorem actual_weighted_h_gradient_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (δ r s : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1) (hr : 0≤r) (hs : 0≤s) (Θ : G) :
    r*‖(-(slackTheta δ r s/slackH δ r s)) • Θ‖≤(r*‖Θ‖)/δ := by
  have H := actual_slack_partition_bounds δ r s hδ.le hδ₁ hr hs
  have hh : 0<slackH δ r s := hδ.trans_le H.2.2.2.2.2.1
  have hRatio : slackTheta δ r s/slackH δ r s≤1/δ := by
    apply (div_le_div_iff₀ hh hδ).mpr
    exact (mul_le_of_le_one_left hδ.le H.2.1).trans (by simpa using H.2.2.2.2.2.1)
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg H.1 hh.le)]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRatio (norm_nonneg Θ)) hr
  calc
    _ ≤ r*(1/δ*‖Θ‖) := h
    _ = _ := by ring

#print axioms actual_slack_theta_h_derivatives
#print axioms actual_weighted_theta_gradient_bound
#print axioms actual_weighted_h_gradient_bound

end
end LiebFiniteSpinSewing
