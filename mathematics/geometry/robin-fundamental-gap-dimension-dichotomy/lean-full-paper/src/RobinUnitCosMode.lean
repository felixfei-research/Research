import RobinSliceRootBounds
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 900000
def unitCosRaw (r t : ℝ) := cos (2*r*t)
def unitCosMass (r : ℝ) := ∫ t in (-1/2:ℝ)..(1/2),unitCosRaw r t^2
def unitCosNormalized (r t : ℝ) := (Real.sqrt (unitCosMass r))⁻¹*unitCosRaw r t
-- Use ordinary real square-root reciprocal to make normalization literal.
theorem unit_cos_mass_lower {r : ℝ} (hr : r∈Icc 0 (π/2)) : (1/4:ℝ)≤unitCosMass r := by
  have hC : Continuous (fun t=>unitCosRaw r t^2) := by unfold unitCosRaw;fun_prop
  have h1 : (1/4:ℝ)≤∫ t in (-1/4:ℝ)..(1/4),unitCosRaw r t^2 := by
    have H : (∫ t in (-1/4:ℝ)..(1/4),(1/2:ℝ))≤∫ t in (-1/4:ℝ)..(1/4),unitCosRaw r t^2 := by
      apply intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _) (hC.intervalIntegrable _ _)
      intro t ht
      have hL : |2*r*t|≤π/4 := by
        rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤(2:ℝ) by norm_num),abs_of_nonneg hr.1]
        have ht' : |t|≤1/4:=abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
        calc
          2*r*|t|≤2*r*(1/4):=mul_le_mul_of_nonneg_left ht' (mul_nonneg (by norm_num) hr.1)
          _≤π/4:=by linarith [hr.2]
      have HC : cos (π/4)≤cos (2*r*t) := by
        rw [←cos_abs (2*r*t)]
        exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hL
      have HP : 0≤cos (π/4) := by rw [cos_pi_div_four]; positivity
      have HS:=pow_le_pow_left₀ HP HC 2
      rw [cos_pi_div_four] at HS
      have hS:=sq_sqrt (by norm_num : (0:ℝ)≤2)
      unfold unitCosRaw
      nlinarith
    norm_num at H ⊢
    exact H
  have h2 : (∫ t in (-1/4:ℝ)..(1/4),unitCosRaw r t^2)≤unitCosMass r := by
    unfold unitCosMass
    rw [intervalIntegral.integral_of_le (by norm_num : (-1/4:ℝ)≤1/4),intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ)≤1/2)]
    apply integral_mono_measure (Measure.restrict_mono (Ioc_subset_Ioc (by norm_num) (by norm_num)) le_rfl)
      (ae_of_all _ fun _=>sq_nonneg _) (hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  exact h1.trans h2
theorem unit_cos_mass_pos {r : ℝ} (hr : r∈Icc 0 (π/2)) : 0<unitCosMass r :=
  (by norm_num : 0<(1/4:ℝ)).trans_le (unit_cos_mass_lower hr)
theorem unit_cos_normalized_mass {r : ℝ} (hr : r∈Icc 0 (π/2)) :
    (∫ t in (-1/2:ℝ)..(1/2),unitCosNormalized r t^2)=1 := by
  unfold unitCosNormalized
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul]
  change (Real.sqrt (unitCosMass r))⁻¹^2*unitCosMass r=1
  rw [inv_pow,Real.sq_sqrt (unit_cos_mass_pos hr).le,inv_mul_cancel₀ (unit_cos_mass_pos hr).ne']
theorem unit_cos_normalization_factor_le {r : ℝ} (hr : r∈Icc 0 (π/2)) :
    (Real.sqrt (unitCosMass r))⁻¹≤2 := by
  have H := Real.sqrt_le_sqrt (unit_cos_mass_lower hr)
  have h0 : Real.sqrt (1/4:ℝ)=1/2 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤1/4)]
    norm_num
  rw [h0] at H
  rw [inv_eq_one_div]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (unit_cos_mass_pos hr))).mpr (by linarith)
theorem unit_cos_normalized_abs_le {r : ℝ} (hr : r∈Icc 0 (π/2)) (t : ℝ) :
    |unitCosNormalized r t|≤2 := by
  unfold unitCosNormalized unitCosRaw
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_cos_le_one _)).trans (unit_cos_normalization_factor_le hr)
#print axioms unit_cos_mass_lower
#print axioms unit_cos_mass_pos
#print axioms unit_cos_normalized_mass
#print axioms unit_cos_normalization_factor_le
#print axioms unit_cos_normalized_abs_le
end RobinFull
