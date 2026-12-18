import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FermiEntropy

noncomputable def h (a b : ℝ) :=
  a * Real.log (a/b) + (1-a)*Real.log ((1-a)/(1-b))

noncomputable def clipped (M a : ℝ) :=
  if a ≤ Real.exp (-M/2) then a else 0

theorem high_entropy {a b x : ℝ}
    (ha : 0<a) (ha1 : a<1) (hb : 0<b) (hb1 : b<1)
    (hexp : b ≤ Real.exp (-x)) (hh : b ≤ a^2) :
    a*(x/2-1) ≤ h a b := by
  have ha' : 0 < 1-a := by linarith
  have hb' : 0 < 1-b := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  rw [Real.log_div hb'.ne' ha'.ne'] at hl
  have hl' := mul_le_mul_of_nonneg_left hl ha'.le
  have hd : (1-a)*((1-b)/(1-a)-1) = a-b := by
    field_simp
    <;> ring
  rw [hd] at hl'
  have hbx := Real.strictMonoOn_log.monotoneOn hb (Real.exp_pos _ ) hexp
  rw [Real.log_exp] at hbx
  have hab := Real.strictMonoOn_log.monotoneOn hb (pow_pos ha 2) hh
  rw [Real.log_pow] at hab
  norm_num at hab
  have hp : x/2 ≤ Real.log (a/b) := by
    rw [Real.log_div ha.ne' hb.ne']
    linarith
  have hp' := mul_le_mul_of_nonneg_left hp ha.le
  unfold h
  rw [Real.log_div ha'.ne' hb'.ne']
  nlinarith

theorem high_or_clipped_coercivity {a b x M : ℝ}
    (ha : 0<a) (ha1 : a<1) (hb : 0<b) (hb1 : b<1)
    (hM : 4 < M) (hx : M ≤ x)
    (hexp : b ≤ Real.exp (-x)) (hh : b ≤ a^2) :
    Real.exp (M/3)*(1+x)*(clipped M a-b)^2/5 ≤ h a b := by
  have H := high_entropy ha ha1 hb hb1 hexp hh
  have h5 : a*(1+x)/5 ≤ h a b := by
    have hx' : 4 ≤ x := by linarith
    nlinarith
  have hxb : 0 ≤ (1+x)/5 := by linarith
  have hgoal : Real.exp (M/3)*(clipped M a-b)^2 ≤ a := by
    unfold clipped
    split
    · rename_i hcut
      have hba : b ≤ a := by nlinarith
      have hsq : (a-b)^2 ≤ a^2 := by nlinarith
      have hp : Real.exp (M/3) * a ≤ 1 := by
        calc
          _ ≤ Real.exp (M/3) * Real.exp (-M/2) :=
            mul_le_mul_of_nonneg_left hcut (Real.exp_pos _).le
          _ = Real.exp (M/3 + -M/2) := (Real.exp_add _ _).symm
          _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      calc
        _ ≤ Real.exp (M/3)*a^2 := mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        _ = (Real.exp (M/3)*a)*a := by ring
        _ ≤ a := by simpa using mul_le_mul_of_nonneg_right hp ha.le
    · rename_i hcut
      have hbM : b ≤ Real.exp (-M) := hexp.trans (Real.exp_le_exp.mpr (by linarith))
      have hsq : b^2 ≤ Real.exp (-M)^2 := by nlinarith [Real.exp_pos (-M)]
      calc
        _ = Real.exp (M/3)*b^2 := by ring
        _ ≤ Real.exp (M/3)*Real.exp (-M)^2 :=
          mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        _ = Real.exp (M/3 + (-M + -M)) := by rw [pow_two,← Real.exp_add,← Real.exp_add]
        _ ≤ Real.exp (-M/2) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ a := le_of_not_ge hcut
  have hmul := mul_le_mul_of_nonneg_right hgoal hxb
  linarith

theorem above_cutoff_squared {a b x M : ℝ}
    (hx : M ≤ x) (hexp : b ≤ Real.exp (-x))
    (hcut : Real.exp (-M/2) ≤ a) : b ≤ a^2 := by
  have h := hexp.trans (Real.exp_le_exp.mpr (neg_le_neg hx))
  have he : Real.exp (-M/2)^2 = Real.exp (-M) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← he] at h
  exact h.trans (by nlinarith [Real.exp_pos (-M/2)])

end FermiEntropy
#print axioms FermiEntropy.high_entropy
#print axioms FermiEntropy.high_or_clipped_coercivity
#print axioms FermiEntropy.above_cutoff_squared
