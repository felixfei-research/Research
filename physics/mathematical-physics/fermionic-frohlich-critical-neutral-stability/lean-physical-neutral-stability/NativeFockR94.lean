import NativeFockR93

/-! Actual bounded globally Lipschitz unit long profile and uniform
Lipschitz of its scaled/translated version on nonzero compact radius
ranges and bounded physical relative positions. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

theorem regular_long_scalar_outer (s:ℝ)(hs:1≤s) :
    regularLongScalar s=coulombPrefactor*s⁻¹ := by
  have ha:cutoffA≤s:=by norm_num [cutoffA] at *;linarith
  have hb:cutoffB<s:=by norm_num [cutoffB] at *;linarith
  unfold regularLongScalar
  rw [max_eq_right ha,actual_unit_cutoff_right _ hb.le,
    cutoff_deriv_zero_on_open_tail _ _ 0 (fun t ht=>actual_unit_cutoff_right _ ht.le) hb]
  ring

theorem fixed_long_unit_lipschitz :
    ∃ B L:ℝ,0≤B ∧ 0≤L ∧ (∀ z:PhysSpace,|fixedRadialLong z|≤B) ∧
      ∀ z w:PhysSpace,|fixedRadialLong z-fixedRadialLong w|≤L*‖z-w‖ := by
  obtain ⟨B,L,hB,hL,hb,hl⟩:=regular_long_scalar_bound_lipschitz
  let c:=coulombPrefactor
  have hc:0≤c:=by unfold c coulombPrefactor;positivity
  have hinner(r s:ℝ)(hr:0≤r)(hs:0≤s)(hr1:r≤1)(hs1:s≤1):
      |regularLongScalar (r^2)-regularLongScalar (s^2)|≤2*L*|r-s|:=by
    have hh:=hl (r^2) (s^2)
    rw [show r^2-s^2=(r-s)*(r+s) by ring,abs_mul,abs_of_nonneg (add_nonneg hr hs)] at hh
    refine hh.trans ?_
    have H:=mul_le_mul_of_nonneg_left (show r+s≤2 by linarith) (show 0≤L*|r-s| by positivity)
    nlinarith only [H]
  have houter(r s:ℝ)(hr:1≤r)(hs:1≤s):
      |regularLongScalar (r^2)-regularLongScalar (s^2)|≤2*c*|r-s|:=by
    have hr0:0<r:=lt_of_lt_of_le zero_lt_one hr
    have hs0:0<s:=lt_of_lt_of_le zero_lt_one hs
    rw [regular_long_scalar_outer _ (by nlinarith only [hr,sq_nonneg (r-1)]),
      regular_long_scalar_outer _ (by nlinarith only [hs,sq_nonneg (s-1)])]
    have hi:|r⁻¹-s⁻¹|≤|r-s|:=by
      rw [show r⁻¹-s⁻¹=(s-r)/(r*s) by field_simp [hr0.ne',hs0.ne'],abs_div,abs_sub_comm s r,
       abs_of_nonneg (mul_nonneg hr0.le hs0.le)]
      apply div_le_self (abs_nonneg _)
      nlinarith only [mul_le_mul hr hs zero_le_one hr0.le]
    have hri:0≤r⁻¹:=inv_nonneg.mpr hr0.le
    have hsi:0≤s⁻¹:=inv_nonneg.mpr hs0.le
    have hn(r:ℝ)(hr:1≤r):r⁻¹≤1:=inv_le_one_of_one_le₀ hr
    have he:(r^2)⁻¹-(s^2)⁻¹=(r⁻¹-s⁻¹)*(r⁻¹+s⁻¹):=by rw [←inv_pow,←inv_pow];ring
    rw [←mul_sub,abs_mul,abs_of_nonneg hc,he,abs_mul,abs_of_nonneg (add_nonneg hri hsi)]
    have H:=mul_le_mul hi (show r⁻¹+s⁻¹≤2 by linarith [hn r hr,hn s hs]) (by positivity) (abs_nonneg (r-s))
    nlinarith only [mul_le_mul_of_nonneg_left H hc]
  let C:=max (2*L) (2*c)
  have hC:0≤C:=le_trans (by positivity) (le_max_left _ _)
  have hrad(r s:ℝ)(hr:0≤r)(hs:0≤s):|regularLongScalar (r^2)-regularLongScalar (s^2)|≤C*|r-s|:=by
    have Hinner (r s:ℝ)(hr:0≤r)(hs:0≤s)(hr1:r≤1)(hs1:s≤1):|regularLongScalar (r^2)-regularLongScalar (s^2)|≤C*|r-s| :=
      (hinner _ _ hr hs hr1 hs1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    have Houter(r s:ℝ)(hr:1≤r)(hs:1≤s):|regularLongScalar (r^2)-regularLongScalar (s^2)|≤C*|r-s| :=
      (houter _ _ hr hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    have Hcross(r s:ℝ)(hr:0≤r)(hr1:r≤1)(hs1:1≤s):|regularLongScalar (r^2)-regularLongScalar (s^2)|≤C*|r-s|:=by
      refine (abs_sub_le _ (regularLongScalar ((1:ℝ)^2)) _).trans ?_
      have H1:=Hinner r 1 hr zero_le_one hr1 le_rfl
      have H2:=Houter 1 s le_rfl hs1
      rw [abs_of_nonpos (sub_nonpos.mpr hr1)] at H1
      rw [abs_of_nonpos (sub_nonpos.mpr hs1)] at H2
      rw [abs_of_nonpos (sub_nonpos.mpr (hr1.trans hs1))]
      linarith only [H1,H2]
    by_cases hr1:r≤1
    · by_cases hs1:s≤1
      · exact Hinner _ _ hr hs hr1 hs1
      · exact Hcross _ _ hr hr1 (le_of_lt (lt_of_not_ge hs1))
    · by_cases hs1:s≤1
      · rw [abs_sub_comm (regularLongScalar (r^2)),abs_sub_comm r]
        exact Hcross _ _ hs hs1 (le_of_lt (lt_of_not_ge hr1))
      · exact Houter _ _ (le_of_lt (lt_of_not_ge hr1)) (le_of_lt (lt_of_not_ge hs1))
  refine ⟨B,C,hB,hC,?_,?_⟩
  · intro z
    rw [fixed_long_regular_scalar_eq]
    exact hb _
  · intro z w
    rw [fixed_long_regular_scalar_eq,fixed_long_regular_scalar_eq]
    exact (hrad _ _ (norm_nonneg _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hC)

theorem actual_bounded_long_profile_lipschitz (δ M A:ℝ)(hδ:0<δ)(hM:0≤M)(hA:0≤A):
    ∃ B L:ℝ,0≤B ∧ 0≤L ∧
      (∀ r : ℝ, δ ≤ r → r ≤ M → ∀ z : PhysSpace, |r⁻¹^2*fixedRadialLong (r⁻¹•z)|≤B) ∧
      ∀ (r s : ℝ), δ ≤ r → δ ≤ s → r ≤ M → s ≤ M → ∀ z w : PhysSpace, ‖z‖ ≤ A → ‖w‖ ≤ A →
        |r⁻¹^2*fixedRadialLong (r⁻¹•z)-s⁻¹^2*fixedRadialLong (s⁻¹•w)|≤L*(|r-s|+‖z-w‖) := by
  obtain ⟨B,L,hB,hL,hb,hl⟩:=fixed_long_unit_lipschitz
  let D:=δ⁻¹
  have hD:0<D:=inv_pos.mpr hδ
  refine ⟨D^2*B,2*D^3*B+D^4*L*A+D^3*L,by positivity,by positivity,?_,?_⟩
  · intro r hr hM z
    have hri:0≤r⁻¹:=inv_nonneg.mpr (hδ.le.trans hr)
    rw [abs_mul,abs_of_nonneg (sq_nonneg r⁻¹)]
    exact mul_le_mul (pow_le_pow_left₀ hri (inv_anti₀ hδ hr) 2) (hb _) (abs_nonneg _) (sq_nonneg _)
  · intro r s hr hs hrM hsM z w hz hw
    have hr0:0<r:=hδ.trans_le hr
    have hs0:0<s:=hδ.trans_le hs
    have hri:0≤r⁻¹:=inv_nonneg.mpr hr0.le
    have hsi:0≤s⁻¹:=inv_nonneg.mpr hs0.le
    have hriB:r⁻¹≤D:=inv_anti₀ hδ hr
    have hsiB:s⁻¹≤D:=inv_anti₀ hδ hs
    have hInv:|r⁻¹-s⁻¹|≤D^2*|r-s|:=by
      rw [show r⁻¹-s⁻¹=(s-r)/(r*s) by field_simp [hr0.ne',hs0.ne'],abs_div,abs_sub_comm s r,abs_of_nonneg (mul_nonneg hr0.le hs0.le)]
      have hh:δ^2≤r*s:=by rw [pow_two];exact mul_le_mul hr hs hδ.le hr0.le
      refine (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hδ _) hh).trans_eq ?_
      unfold D
      field_simp [hδ.ne']
    have hInv2:|r⁻¹^2-s⁻¹^2|≤2*D^3*|r-s|:=by
      rw [show r⁻¹^2-s⁻¹^2=(r⁻¹-s⁻¹)*(r⁻¹+s⁻¹) by ring,abs_mul,abs_of_nonneg (add_nonneg hri hsi)]
      have H:=mul_le_mul hInv (show r⁻¹+s⁻¹≤2*D by linarith) (add_nonneg hri hsi) (by positivity : 0≤D^2*|r-s|)
      nlinarith only [H]
    have hZ:‖r⁻¹•z-s⁻¹•w‖≤D*‖z-w‖+D^2*A*|r-s|:=by
      rw [show r⁻¹•z-s⁻¹•w=r⁻¹•(z-w)+(r⁻¹-s⁻¹)•w by rw [smul_sub,sub_smul];abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hri]
      have H1:=mul_le_mul_of_nonneg_right hriB (norm_nonneg (z-w))
      have H2:=mul_le_mul hInv hw (norm_nonneg _) (by positivity : 0≤D^2*|r-s|)
      nlinarith only [H1,H2]
    let u:=fixedRadialLong (r⁻¹•z)
    let v:=fixedRadialLong (s⁻¹•w)
    change |r⁻¹^2*u-s⁻¹^2*v|≤_
    rw [show r⁻¹^2*u-s⁻¹^2*v=(r⁻¹^2-s⁻¹^2)*u+s⁻¹^2*(u-v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg s⁻¹)]
    have H1:=mul_le_mul hInv2 (hb (r⁻¹•z)) (abs_nonneg _) (by positivity : 0≤2*D^3*|r-s|)
    have H2:=mul_le_mul (pow_le_pow_left₀ hsi hsiB 2) ((hl _ _).trans (mul_le_mul_of_nonneg_left hZ hL))
      (abs_nonneg _) (sq_nonneg D)
    change |r⁻¹^2-s⁻¹^2| *|u|+s⁻¹^2*|u-v|≤_
    have H3:0≤(2*D^3*B+D^4*L*A)*‖z-w‖:=by positivity
    have H4:0≤D^3*L*|r-s|:=by positivity
    nlinarith only [H1,H2,H3,H4]

end NeutralFrohlichFock
