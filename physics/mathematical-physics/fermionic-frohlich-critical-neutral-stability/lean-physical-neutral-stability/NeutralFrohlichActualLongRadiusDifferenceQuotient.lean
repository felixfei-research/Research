import NeutralFrohlichActualLongFieldLipschitz

/-! Explicit locally uniform pointwise L² majorant for the
difference quotient in the long radius. Its support is in a
fixed physical ball; the singular inverse-square exterior cancels. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace NeutralFrohlichGram

def fixedLongRadiusQuotient (R S:ℝ) (a y:PhysSpace):ℝ :=
  (scaledShortProfile S ((S⁻¹)^2) fixedRadialLong a y-
    scaledShortProfile R ((R⁻¹)^2) fixedRadialLong a y)/(S-R)

def fixedLongQuotientConst (R:ℝ):ℝ :=
  coulombPrefactor*cutoffMass⁻¹*132/R^3

lemma actual_inverse_sq_diff_local (R S:ℝ) (hR:0<R)
    (hlo:R/2≤S) (hhi:S≤2*R):
    |(S⁻¹)^2-(R⁻¹)^2|≤(12/R^3)*|S-R| := by
  have hS:0<S:=(by positivity : 0<R/2).trans_le hlo
  have he:(S⁻¹)^2-(R⁻¹)^2 = (R-S)*(R+S)/(S^2*R^2):=by
    field_simp [hR.ne',hS.ne'];ring
  rw [he,abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤R+S),abs_of_nonneg (by positivity : 0≤S^2*R^2),abs_sub_comm]
  have hden:(R^4/4)≤S^2*R^2:=by
    have h:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0≤R/2) hlo 2) (sq_nonneg R)
    nlinarith only [h]
  have hcoef:(R+S)/(S^2*R^2)≤12/R^3:=by
    calc
      _≤(3*R)/(S^2*R^2):=div_le_div_of_nonneg_right (by linarith) (by positivity)
      _≤(3*R)/(R^4/4):=div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _=12/R^3:=by field_simp [hR.ne'];norm_num
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hcoef (abs_nonneg _)).trans_eq (by ring)

lemma fixed_long_quotient_const_nonneg (R:ℝ) (hR:0<R):0≤fixedLongQuotientConst R:=by
  unfold fixedLongQuotientConst coulombPrefactor
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr cutoff_mass_pos.le)) (by norm_num)) (by positivity)

theorem actual_long_radius_quotient_dominated (R S:ℝ) (hR:0<R) (hlo:R/2≤S) (hhi:S≤2*R)
    (hne:S≠R) (a y:PhysSpace):
    |fixedLongRadiusQuotient R S a y|≤
      (Metric.closedBall a (2*R)).indicator (fun _=>fixedLongQuotientConst R) y := by
  have hS:0<S:=(by positivity :0<R/2).trans_le hlo
  have hc:0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
  have hD:0≤cutoffMass⁻¹:=inv_nonneg.mpr cutoff_mass_pos.le
  by_cases hy:y∈Metric.closedBall a (2*R)
  · have hy':‖y-a‖≤2*R:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
    have hq := actual_long_field_inv_sq_lipschitz ((R⁻¹)^2) ((S⁻¹)^2) (‖y-a‖^2) (sq_nonneg _) (sq_nonneg _)
    have ht:(R⁻¹)^2*‖y-a‖^2≤4:=by
      have h:=pow_le_pow_left₀ (norm_nonneg _) hy' 2
      have hh:=mul_le_mul_of_nonneg_left h (sq_nonneg R⁻¹)
      have he:(R⁻¹)^2*(2*R)^2=4:=by field_simp [hR.ne'];norm_num
      rwa [he] at hh
    have hq1 : |longFieldAtInvSq ((S⁻¹)^2) (‖y-a‖^2)-longFieldAtInvSq ((R⁻¹)^2) (‖y-a‖^2)|
        ≤coulombPrefactor*cutoffMass⁻¹*11*|(S⁻¹)^2-(R⁻¹)^2|:=by
      refine hq.trans ?_
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith only [ht]) (mul_nonneg hc hD)
    have hq2:=mul_le_mul_of_nonneg_left (actual_inverse_sq_diff_local R S hR hlo hhi)
      (show 0≤coulombPrefactor*cutoffMass⁻¹*11 by positivity)
    unfold fixedLongRadiusQuotient
    rw [indicator_of_mem hy,actual_long_field_inv_sq S hS,actual_long_field_inv_sq R hR,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).2
    have h:=hq1.trans hq2
    unfold fixedLongQuotientConst
    exact h.trans_eq (by ring)
  · have hy':2*R<‖y-a‖:=lt_of_not_ge (show ¬‖y-a‖≤2*R from by simpa [Metric.mem_closedBall,dist_eq_norm] using hy)
    have hr:R≤‖y-a‖:=by linarith
    have hs:S≤‖y-a‖:=hhi.trans hy'.le
    unfold fixedLongRadiusQuotient
    rw [indicator_of_notMem hy,actual_long_field_difference_exterior S R hS hR a y hs hr,sub_self,zero_div,abs_zero]

theorem actual_long_radius_derivative_dominated (R:ℝ) (hR:0<R) (a y:PhysSpace):
    |scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a y|≤
      (Metric.closedBall a (2*R)).indicator (fun _=>fixedLongQuotientConst R) y := by
  have hc:0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
  have hD:0≤cutoffMass⁻¹:=inv_nonneg.mpr cutoff_mass_pos.le
  by_cases hy:y∈Metric.closedBall a (2*R)
  · unfold scaledShortProfile fixedLongQuotientConst
    rw [indicator_of_mem hy,abs_mul,abs_of_nonneg (by positivity : 0≤(R⁻¹)^3)]
    have h:=mul_le_mul_of_nonneg_left (fixed_long_derivative_bound (R⁻¹ • (y-a)))
      (show 0≤(R⁻¹)^3 by positivity)
    refine h.trans ?_
    have he:(R⁻¹)^3*(coulombPrefactor*10*cutoffMass⁻¹)=coulombPrefactor*10*cutoffMass⁻¹/R^3:=by
      field_simp [hR.ne']
    rw [he]
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg hc hD]) (by positivity)
  · have hy':2*R<‖y-a‖:=lt_of_not_ge (show ¬‖y-a‖≤2*R from by simpa [Metric.mem_closedBall,dist_eq_norm] using hy)
    have hs:1≤‖R⁻¹ • (y-a)‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),←div_eq_inv_mul]
      exact (le_div_iff₀ hR).2 (by linarith)
    unfold scaledShortProfile
    rw [indicator_of_notMem hy,fixed_long_derivative_support _ hs,mul_zero,abs_zero]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_inverse_sq_diff_local
#print axioms NeutralFrohlichGram.actual_long_radius_quotient_dominated
#print axioms NeutralFrohlichGram.actual_long_radius_derivative_dominated
