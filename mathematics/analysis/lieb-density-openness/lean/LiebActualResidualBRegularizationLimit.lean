import LiebActualRegularizedBContinuous

/-! Exact removal of the smooth residual regularization at every
nonnegative r,s, including the origin and r=s. The chosen derivative
on the diagonal is the s-side derivative, consistent by locality. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing

def actualBRCoeff (δ r s : ℝ) :=
  if r<s then -((slackC δ)^2*r)/slackB δ r s else 0
def actualBSCoeff (δ r s : ℝ) :=
  if r<s then s/slackB δ r s else if 0<s then δ else 0

theorem actual_slack_B_positive_part_identity (δ r s : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : 0≤r) (hs : 0≤s) :
    slackB δ r s=Real.sqrt (δ^2*s^2+(slackC δ)^2*max (s^2-r^2) 0) := by
  have hd : δ^2≤1 := by simpa only [one_pow] using (sq_le_sq₀ hδ.le zero_le_one).mpr hδ1
  have hC : (slackC δ)^2=1-δ^2 := Real.sq_sqrt (by linarith)
  unfold slackB
  congr 1
  by_cases h : r≤s
  · have h2 := (sq_le_sq₀ hr hs).mpr h
    rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h2),hC]
    ring
  · have h2 := (sq_le_sq₀ hs hr).mpr (le_of_not_ge h)
    rw [min_eq_right (le_of_not_ge h),max_eq_right (sub_nonpos.mpr h2),hC]
    ring

theorem actual_slack_B_at_least (δ r s : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : 0≤r) (hs : 0≤s) (h : s≤r) :
    slackB δ r s=δ*s := by
  rw [actual_slack_B_positive_part_identity δ r s hδ hδ1 hr hs,max_eq_right (sub_nonpos.mpr ((sq_le_sq₀ hs hr).mpr h))]
  simp only [mul_zero,add_zero,←mul_pow,Real.sqrt_sq (mul_nonneg hδ.le hs)]

theorem actual_regularized_B_pointwise_limits (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hL : Tendsto ε atTop (𝓝 0))
    (r s : ℝ) (hr : 0≤r) (hs : 0≤s) :
    Tendsto (fun n=>actualRegularizedB δ (ε n) r s) atTop (𝓝 (slackB δ r s)) ∧
    Tendsto (fun n=>actualRegularizedBRJet δ (ε n) r s) atTop (𝓝 (actualBRCoeff δ r s)) ∧
    Tendsto (fun n=>actualRegularizedBSJet δ (ε n) r s) atTop (𝓝 (actualBSCoeff δ r s)) := by
  have ⟨hP,hD⟩ := actual_smooth_pos_part_approx_limit ε hε hL (s^2-r^2)
  have hA := ((tendsto_const_nhds (x:=δ^2*s^2)).add (hP.const_mul ((slackC δ)^2))).add (hL.pow 2)
  have hR : Tendsto (fun n=>actualRegularizedBRadius δ (ε n) r s) atTop (𝓝 (slackB δ r s)) := by
    rw [actual_slack_B_positive_part_identity δ r s hδ hδ1 hr hs]
    simpa only [actualRegularizedBRadius,Function.comp_apply,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] using
      (Real.continuous_sqrt.tendsto _).comp hA
  refine ⟨by simpa only [actualRegularizedB,sub_zero] using hR.sub hL,?_⟩
  by_cases ht : 0<s
  · have hB : 0<slackB δ r s := (mul_pos hδ ht).trans_le (actual_slack_partition_bounds δ r s hδ.le hδ1 hr hs).2.2.2.2.2.2.1
    by_cases hlt : r<s
    · have hsq : 0<s^2-r^2 := sub_pos.mpr ((sq_lt_sq₀ hr hs).mpr hlt)
      rw [if_pos hsq] at hD
      constructor
      · unfold actualBRCoeff
        rw [if_pos hlt]
        have h := (((hD.const_mul ((slackC δ)^2)).mul_const r).neg).div hR hB.ne'
        simpa only [actualRegularizedBRJet,mul_one] using h
      · unfold actualBSCoeff
        rw [if_pos hlt]
        have h := (((tendsto_const_nhds (x:=δ^2)).add (hD.const_mul ((slackC δ)^2))).mul_const s).div hR hB.ne'
        have hC : (slackC δ)^2=1-δ^2 := Real.sq_sqrt (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)])
        convert h using 1
        simp [actualRegularizedBSJet,hC]
    · have hle : s≤r := le_of_not_gt hlt
      have hsq : ¬0<s^2-r^2 := not_lt.mpr (sub_nonpos.mpr ((sq_le_sq₀ hs hr).mpr hle))
      rw [if_neg hsq] at hD
      constructor
      · unfold actualBRCoeff; rw [if_neg hlt]
        simpa only [actualRegularizedBRJet,mul_zero,zero_mul,neg_zero,zero_div] using
          (((hD.const_mul ((slackC δ)^2)).mul_const r).neg).div hR hB.ne'
      · unfold actualBSCoeff; rw [if_neg hlt,if_pos ht]
        have h := (((tendsto_const_nhds (x:=δ^2)).add (hD.const_mul ((slackC δ)^2))).mul_const s).div hR hB.ne'
        rw [actual_slack_B_at_least δ r s hδ hδ1 hr hs hle] at h
        convert h using 1
        simp only [mul_zero,add_zero]
        field_simp [hδ.ne',ht.ne']
  · have hz : s=0 := le_antisymm (le_of_not_gt ht) hs
    subst s
    have hh : ¬r<0 := not_lt.mpr hr
    have hR0 n : actualRegularizedBRJet δ (ε n) r 0=0 := by
      have hd := (actual_smooth_pos_part_zero (ε n) (0^2-r^2) (hε n) (by nlinarith [sq_nonneg r])).2
      unfold actualRegularizedBRJet
      rw [hd,mul_zero,zero_mul,neg_zero,zero_div]
    constructor
    · simp [actualBRCoeff,hh,hR0]
    · simp [actualBSCoeff,hh,actualRegularizedBSJet]
#print axioms actual_slack_B_positive_part_identity
#print axioms actual_slack_B_at_least
#print axioms actual_regularized_B_pointwise_limits
end LiebFiniteSpinSewing
