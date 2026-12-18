import GWNoACWords

open scoped BigOperators
open Function
noncomputable section
namespace GWNoAC

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def weight3 (a b : ℝ) : Fin 3→ℝ := ![a,b,1-a-b]

def action3 (U H : F≃ₗᵢ[ℝ] F) (R : F→ₗ[ℝ] F) : Fin 3→F→ₗ[ℝ] F :=
  ![U.toLinearEquiv.toLinearMap,U.toLinearEquiv.toLinearMap.comp H.toLinearEquiv.toLinearMap,R]

def singleStep (a b : ℝ) (U H : F≃ₗᵢ[ℝ] F) (R : F→ₗ[ℝ] F) : F→F :=
  averageOperator (weight3 a b) (action3 U H R)

theorem singleStep_contract (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b≤1)
    (U H : F≃ₗᵢ[ℝ] F) (R : F→ₗ[ℝ] F) (hR : ∀ x,‖R x‖≤‖x‖) (x : F) :
    ‖singleStep a b U H R x‖≤‖x‖ := by
  have hC : 0≤1-a-b := by linarith
  have h : singleStep a b U H R x = a • U x + b • U (H x) + (1-a-b) • R x := by
    simp [singleStep,averageOperator,weight3,action3,Fin.sum_univ_succ,add_assoc]
  rw [h]
  have hA := norm_add_le (a • U x+b • U (H x)) ((1-a-b) • R x)
  have hB := norm_add_le (a • U x) (b • U (H x))
  have hR' := mul_le_mul_of_nonneg_left (hR x) hC
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hC,
    U.norm_map,H.norm_map] at hA hB
  linarith [show a*‖x‖+b*‖x‖+(1-a-b)*‖x‖=‖x‖ by ring]

theorem norm_iterate_isometry_sub (U : F≃ₗᵢ[ℝ] F) (n : ℕ) (x y : F) :
    ‖U^[n] x-U^[n] y‖=‖x-y‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',←map_sub,U.norm_map,ih]

theorem exact_two_or_four_step_gap (a b ell κ : ℝ) (hell : 0<ell) (hell1 : ell≤1) (hκ : 0<κ)
    (ha : ell≤a) (hb : ell≤b) (hab : a+b≤1)
    (U H : F≃ₗᵢ[ℝ] F) (R : F→ₗ[ℝ] F) (hR : ∀ x,‖R x‖≤‖x‖)
    (n : ℕ) (hn : n=1∨n=3)
    (gap : ∀ x,κ*‖x‖^2≤‖x-H x‖^2+‖U^[n] x-H (U^[n] x)‖^2) (x : F) :
    ‖(singleStep a b U H R)^[4] x‖^2 ≤ (1-ell^8*κ/2)*‖x‖^2 := by
  let t := action3 U H R
  have hA : 0≤a := hell.le.trans ha
  have hB : 0≤b := hell.le.trans hb
  have hAB : 0≤1-a-b := by linarith
  have hOne : ∑ i,weight3 a b i=1 := by simp [weight3,Fin.sum_univ_succ]
  have hw (i : Fin 3) : 0≤weight3 a b i := by fin_cases i <;> simp [weight3] <;> linarith
  have hT (i : Fin 3) (f : F) : ‖t i f‖≤‖f‖ := by fin_cases i <;> simp [t,action3,hR]
  have hn0 : 0<n := by rcases hn with h|h <;> rw [h] <;> decide
  have h := average_labeled_pairs (weight3 a b) t hOne hw
    (by simpa [weight3] using hell.trans_le ha) (by simpa [weight3] using hell.trans_le hb) hT n hn0 x
  have hEq0 : (t 0 : F→F)=U := rfl
  have hEq1 (x : F) : t 1 x=U (H x) := rfl
  have hFirst : ‖(t 0)^[n+1] x-t 1 ((t 0)^[n] x)‖ = ‖U^[n] x-H (U^[n] x)‖ := by
    rw [hEq0,hEq1,iterate_succ_apply',←map_sub,U.norm_map]
  have hLast : ‖(t 0)^[n+1] x-(t 0)^[n] (t 1 x)‖ = ‖x-H x‖ := by
    rw [hEq0,hEq1,iterate_succ_apply,norm_iterate_isometry_sub,←map_sub,U.norm_map]
  rw [hFirst,hLast] at h
  have h' : ‖(singleStep a b U H R)^[n+1] x‖^2+
      (a^(2*n+1)*b/2)*(‖U^[n] x-H (U^[n] x)‖^2+‖x-H x‖^2)≤‖x‖^2 := by
    simpa [singleStep,weight3,t] using h
  have hPow : ell^8≤a^(2*n+1)*b := by
    have hm : 2*n+1+1≤8 := by rcases hn with h|h <;> omega
    calc
      _ ≤ ell^(2*n+1+1) := pow_le_pow_of_le_one hell.le hell1 hm
      _ = ell^(2*n+1)*ell := by rw [pow_succ]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hell.le ha _) hb hell.le (by positivity)
  have hg : (ell^8*κ/2)*‖x‖^2 ≤
      (a^(2*n+1)*b/2)*(‖U^[n] x-H (U^[n] x)‖^2+‖x-H x‖^2) := by
    have hh := mul_le_mul (div_le_div_of_nonneg_right hPow (by norm_num : (0:ℝ)≤2))
      (by simpa only [add_comm] using gap x) (show 0≤κ*‖x‖^2 by positivity) (by positivity)
    convert hh using 1 <;> ring
  have hh : ‖(singleStep a b U H R)^[n+1] x‖^2≤(1-ell^8*κ/2)*‖x‖^2 := by nlinarith
  rcases hn with h|h
  · rw [h] at hh
    have h3 := singleStep_contract a b hA hB hab U H R hR ((singleStep a b U H R)^[2] x)
    have h4 := singleStep_contract a b hA hB hab U H R hR ((singleStep a b U H R)^[3] x)
    have hNorm : ‖(singleStep a b U H R)^[4] x‖≤‖(singleStep a b U H R)^[2] x‖ := by
      rw [←iterate_succ_apply' (singleStep a b U H R) 2 x] at h3
      rw [←iterate_succ_apply' (singleStep a b U H R) 3 x] at h4
      exact h4.trans h3
    exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans hh
  · simpa only [h] using hh

#print axioms exact_two_or_four_step_gap
end GWNoAC
