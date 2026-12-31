import Mathlib.Tactic
noncomputable section
open Real Set
namespace BaurAnnulus

/-- Regular normalized solution coefficients of x v''+(m+1−x)v'+νv=0.
The recurrence is exact for every real ν and every nonnegative angular label. -/
def baurKummerCoeff (m : ℕ) (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ((k:ℝ)-ν) * baurKummerCoeff m ν k / (((k:ℝ)+1)*((m:ℝ)+(k:ℝ)+1))

theorem baur_kummer_coefficient_recurrence (m k : ℕ) (ν : ℝ) :
    ((k:ℝ)+1)*((m:ℝ)+(k:ℝ)+1)*baurKummerCoeff m ν (k+1)=
      ((k:ℝ)-ν)*baurKummerCoeff m ν k := by
  rw [baurKummerCoeff]
  field_simp

theorem baur_kummer_coeff_one (m : ℕ) (ν : ℝ) : baurKummerCoeff m ν 1= -ν/((m:ℝ)+1) := by
  simp [baurKummerCoeff]

theorem baur_kummer_coeff_abs_bound (m k : ℕ) {ν : ℝ} (hν0 : 0≤ν) (hν1 : ν≤1) :
    |baurKummerCoeff m ν k|≤(Nat.factorial k:ℝ)⁻¹ := by
  induction k with
  | zero => norm_num [baurKummerCoeff]
  | succ k ih =>
    rw [baurKummerCoeff,abs_div,abs_mul]
    have H : |(k:ℝ)-ν|≤(k:ℝ)+1 := by
      rw [abs_le]
      constructor <;> linarith [show (0:ℝ)≤k by positivity]
    have Pd : 0<((k:ℝ)+1)*((m:ℝ)+(k:ℝ)+1) := by positivity
    rw [abs_of_pos Pd]
    have Hmul := mul_le_mul H ih (abs_nonneg _) (by positivity : 0≤(k:ℝ)+1)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    apply (div_le_iff₀ Pd).mpr
    calc
      |(k:ℝ)-ν| * |baurKummerCoeff m ν k|≤((k:ℝ)+1)*(Nat.factorial k:ℝ)⁻¹ := Hmul
      _ ≤ (((k:ℝ)+1)*(Nat.factorial k:ℝ))⁻¹*(((k:ℝ)+1)*((m:ℝ)+(k:ℝ)+1)) := by
        have hk : 0<(k:ℝ)+1 := by positivity
        have hf : 0<(Nat.factorial k:ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hm : 0≤(m:ℝ) := by positivity
        field_simp
        nlinarith

theorem baur_kummer_coeff_nonpos (m k : ℕ) {ν : ℝ} (hν0 : 0≤ν) (hν1 : ν≤1) :
    baurKummerCoeff m ν (k+1)≤0 := by
  induction k with
  | zero =>
    rw [baur_kummer_coeff_one]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  | succ k ih =>
    rw [baurKummerCoeff]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos (by push_cast; linarith [show (0:ℝ)≤k by positivity]) ih
    · positivity

theorem baur_kummer_coeff_zero_parameter (m k : ℕ) : baurKummerCoeff m 0 (k+1)=0 := by
  induction k with
  | zero => simp [baurKummerCoeff]
  | succ k ih => rw [baurKummerCoeff,ih,mul_zero,zero_div]

theorem baur_kummer_coeff_one_parameter_tail (m k : ℕ) : baurKummerCoeff m 1 (k+2)=0 := by
  induction k with
  | zero => norm_num [baurKummerCoeff]
  | succ k ih => rw [show k+1+2=k+2+1 by omega,baurKummerCoeff,ih,mul_zero,zero_div]

theorem baur_kummer_coeff_continuous (m k : ℕ) : Continuous (fun ν : ℝ => baurKummerCoeff m ν k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [baurKummerCoeff]
    exact ((continuous_const.sub continuous_id).mul ih).div_const _

#print axioms baur_kummer_coefficient_recurrence
#print axioms baur_kummer_coeff_abs_bound
#print axioms baur_kummer_coeff_nonpos
#print axioms baur_kummer_coeff_zero_parameter
#print axioms baur_kummer_coeff_one_parameter_tail
#print axioms baur_kummer_coeff_continuous
end BaurAnnulus
