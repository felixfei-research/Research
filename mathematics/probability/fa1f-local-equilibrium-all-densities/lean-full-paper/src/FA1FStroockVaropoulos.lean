import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
noncomputable section
open MeasureTheory
open scoped Interval
namespace FA1FLine

private theorem rpow_interval_cauchy {a b r : ℝ} (ha : 0≤a) (hab : a<b) (hr : 0≤r) :
    ((∫ x in a..b,x^r))^2 ≤ (b-a)*(∫ x in a..b,x^(2*r)) := by
  let I := ∫ x in a..b,x^r
  let J := ∫ x in a..b,x^(2*r)
  let c := I/(b-a)
  have hI : IntervalIntegrable (fun x:ℝ=>x^r) volume a b :=
    intervalIntegral.intervalIntegrable_rpow (Or.inl hr)
  have hJ : IntervalIntegrable (fun x:ℝ=>x^(2*r)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow (Or.inl (by positivity))
  have hC : IntervalIntegrable (fun _ :ℝ=>c^2) volume a b := intervalIntegrable_const
  have hL : IntervalIntegrable (fun x:ℝ=>2*c*x^r) volume a b := hI.const_mul _
  have E : ∀ x∈Set.uIcc a b,(x^r-c)^2=x^(2*r)-2*c*x^r+c^2 := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    have hx0 : 0≤x := ha.trans hx.1
    rw [mul_comm 2 r,Real.rpow_mul hx0,Real.rpow_two]
    ring
  have H : 0≤∫ x in a..b,(x^r-c)^2 := intervalIntegral.integral_nonneg_of_forall hab.le (fun x=>sq_nonneg _)
  rw [intervalIntegral.integral_congr E,intervalIntegral.integral_add (hJ.sub hL) hC,
    intervalIntegral.integral_sub hJ hL,intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at H
  change 0≤J-2*c*I+(b-a)*c^2 at H
  have Hp := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hab.le)
  rw [mul_zero] at Hp
  change 0≤(b-a)*(J-2*c*I+(b-a)*c^2) at Hp
  dsimp [c] at Hp
  field_simp [sub_ne_zero.mpr (Ne.symm hab.ne)] at Hp
  have Hpos : 0<(b-a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hab.ne))
  nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg I)]

theorem stroock_varopoulos {a b p : ℝ} (ha : 0≤a) (hb : 0≤b) (hp : 2≤p) :
    4*(p-1)*(a^(p/2)-b^(p/2))^2 ≤ p^2*((a-b)*(a^(p-1)-b^(p-1))) := by
  have ordered (a b : ℝ) (ha : 0≤a) (hab : a<b) :
      4*(p-1)*(b^(p/2)-a^(p/2))^2 ≤ p^2*((b-a)*(b^(p-1)-a^(p-1))) := by
    let r := p/2-1
    have hr : 0≤r := by dsimp [r];linarith
    have H := rpow_interval_cauchy ha hab hr
    rw [integral_rpow (Or.inl (show -1<r by linarith)),
      integral_rpow (Or.inl (show -1<2*r by linarith))] at H
    have R1 : r+1=p/2 := by dsimp [r];ring
    have R2 : 2*r+1=p-1 := by dsimp [r];ring
    rw [R1,R2] at H
    have Hp2 : 0<p/2 := by linarith
    have Hp1 : 0<p-1 := by linarith
    rw [div_pow] at H
    have K := (div_le_iff₀ (sq_pos_of_ne_zero Hp2.ne')).mp H
    have L := mul_le_mul_of_nonneg_right K Hp1.le
    rw [mul_assoc,mul_comm ((p/2)^2) (p-1),←mul_assoc] at L
    have E : ((b-a)*((b^(p-1)-a^(p-1))/(p-1)))*(p-1) =
      (b-a)*(b^(p-1)-a^(p-1)) := by field_simp
    calc
      _ = 4*((b^(p/2)-a^(p/2))^2*(p-1)) := by ring
      _ ≤ 4*(((b-a)*((b^(p-1)-a^(p-1))/(p-1)))*((p/2)^2)*(p-1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right K Hp1.le
      _ = _ := by
        rw [mul_right_comm _ ((p/2)^2) (p-1),E]
        ring
  rcases lt_trichotomy a b with h|h|h
  · have H := ordered a b ha h
    linarith only [H]
  · subst b; simp
  · exact ordered b a hb h

#print axioms stroock_varopoulos
end FA1FLine
