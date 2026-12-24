import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open Real intervalIntegral
noncomputable section
namespace OseenFlat

def avg (f : ℝ→ℝ) : ℝ := (∫ x in 0..2*Real.pi,f (Real.cos x))/(2*Real.pi)

theorem avg_const (k : ℝ) : avg (fun _ => k)=k := by
  unfold avg
  rw [intervalIntegral.integral_const]
  simp [smul_eq_mul]
  try field_simp [Real.pi_ne_zero]

theorem avg_add {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x+g x)=avg f+avg g := by
  unfold avg
  have hh := intervalIntegral.integral_add
    ((hf.comp Real.continuous_cos).intervalIntegrable (μ:=MeasureTheory.volume) 0 (2*Real.pi))
    ((hg.comp Real.continuous_cos).intervalIntegrable (μ:=MeasureTheory.volume) 0 (2*Real.pi))
  simp only [Function.comp_apply] at hh
  change (∫ x in 0..2*Real.pi, f (Real.cos x)+g (Real.cos x))/(2*Real.pi) = _
  rw [hh,add_div]

theorem avg_sub {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x-g x)=avg f-avg g := by
  unfold avg
  have hh := intervalIntegral.integral_sub
    ((hf.comp Real.continuous_cos).intervalIntegrable (μ:=MeasureTheory.volume) 0 (2*Real.pi))
    ((hg.comp Real.continuous_cos).intervalIntegrable (μ:=MeasureTheory.volume) 0 (2*Real.pi))
  simp only [Function.comp_apply] at hh
  change (∫ x in 0..2*Real.pi, f (Real.cos x)-g (Real.cos x))/(2*Real.pi) = _
  rw [hh,sub_div]

theorem avg_mul_const (k : ℝ) (f : ℝ→ℝ) :
    avg (fun x => k*f x)=k*avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul]
  ring

theorem avg_cos_pow_recurrence (n : ℕ) :
    avg (fun c => c^(n+2))=((n+1:ℕ):ℝ)/(n+2)*avg (fun c => c^n) := by
  unfold avg
  rw [integral_cos_pow]
  simp only [Real.sin_two_pi,Real.sin_zero,mul_zero,sub_zero,zero_div,zero_add]
  push_cast
  ring

theorem avg_pow0 : avg (fun c => c^0)=1 := by simp only [pow_zero]; exact avg_const 1
theorem avg_pow2 : avg (fun c => c^2)=1/2 := by
  have h := avg_cos_pow_recurrence 0
  norm_num at h
  rw [avg_const 1] at h
  linarith only [h]
theorem avg_pow4 : avg (fun c => c^4)=3/8 := by
  have h := avg_cos_pow_recurrence 2
  norm_num at h
  rw [avg_pow2] at h
  linarith only [h]
theorem avg_pow6 : avg (fun c => c^6)=5/16 := by
  have h := avg_cos_pow_recurrence 4
  norm_num at h
  rw [avg_pow4] at h
  linarith only [h]
theorem avg_pow8 : avg (fun c => c^8)=35/128 := by
  have h := avg_cos_pow_recurrence 6
  norm_num at h
  rw [avg_pow6] at h
  linarith only [h]
theorem avg_pow10 : avg (fun c => c^10)=63/256 := by
  have h := avg_cos_pow_recurrence 8
  norm_num at h
  rw [avg_pow8] at h
  linarith only [h]

def S0 (a c : ℝ) : ℝ := 2+a^2*(2*c^2-5/4)
def V0 (a c : ℝ) : ℝ := a*c/2+a^3*c*((4/3)*c^2-5/4)
def St (c : ℝ) : ℝ := 7/8+(5/4)*c^2+c^4/12
def Vt (c : ℝ) : ℝ := -c/8+(23/24)*c^3+c^5/120

theorem actual_middle_polynomial_mean (a : ℝ) :
    avg (fun c => (S0 a c)^2+8*(V0 a c)^2-4)=-7*a^4/16+25*a^6/36 := by
  have h : (fun c => (S0 a c)^2+8*(V0 a c)^2-4) =
      (fun c => a^2*(10*c^2-5)+a^4*((44/3)*c^4-15*c^2+25/16)+
        a^6*((128/9)*c^6-(80/3)*c^4+(25/2)*c^2)) := by
    funext c
    unfold S0 V0
    ring
  rw [h]
  repeat' first
    | rw [avg_add (by fun_prop) (by fun_prop)]
    | rw [avg_sub (by fun_prop) (by fun_prop)]
    | rw [avg_mul_const]
    | rw [avg_const]
    | rw [avg_pow2]
    | rw [avg_pow4]
    | rw [avg_pow6]
  ring

theorem actual_last_polynomial_mean :
    avg (fun c => (St c)^2+8*(Vt c)^2-4)=18173/76800 := by
  have h : (fun c => (St c)^2+8*(Vt c)^2-4)=
      (fun c => -207/64+(37/16)*c^2-(5/24)*c^4+
        (1357/180)*c^6+(97/720)*c^8+(1/1800)*c^10) := by
    funext c
    unfold St Vt
    ring
  rw [h]
  repeat' first
    | rw [avg_add (by fun_prop) (by fun_prop)]
    | rw [avg_sub (by fun_prop) (by fun_prop)]
    | rw [avg_mul_const]
    | rw [avg_const]
    | rw [avg_pow2]
    | rw [avg_pow4]
    | rw [avg_pow6]
    | rw [avg_pow8]
    | rw [avg_pow10]
  norm_num

#print axioms avg_pow10
#print axioms actual_middle_polynomial_mean
#print axioms actual_last_polynomial_mean
end OseenFlat
