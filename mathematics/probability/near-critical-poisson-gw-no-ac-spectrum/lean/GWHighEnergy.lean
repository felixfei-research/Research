import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace GWHighEnergy
@[ext] structure M where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
def mul (A B : M) : M :=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d⟩
def det (A : M) := A.a*A.d-A.b*A.c
def adj (A : M) : M := ⟨A.d,-A.b,-A.c,A.a⟩
def upper (p : ℝ) : M := ⟨1,p,0,1⟩
def lower (p : ℝ) : M := ⟨1,0,p,1⟩
def diag (k : ℝ) : M := ⟨k,0,0,1⟩
def g (E : ℝ) : M := ⟨0,-1,1,E⟩
theorem cube_lower_left (E : ℝ) :
    (mul (mul (g E) (g E)) (g E)).c = E^2-1 := by simp [mul,g]; ring
theorem conjugate_explicit (a b c d t : ℝ) (h : det ⟨a,b,c,d⟩ = 1) :
    mul (mul (adj ⟨a,b,c,d⟩) (upper t)) ⟨a,b,c,d⟩ =
      ⟨1+t*d*c,t*d^2,-t*c^2,1-t*d*c⟩ := by
  change a*d-b*c = 1 at h
  ext <;> simp only [mul,adj,upper] <;> nlinarith

theorem normalized (t c d : ℝ) (hc : c ≠ 0) :
    let k := |c|
    let conj := fun A => mul (mul (diag k) (mul (mul (upper (d/c)) A)
      (upper (-d/c)))) (diag (1/k))
    conj (upper t) = upper (k*t) ∧
    conj ⟨1+t*d*c,t*d^2,-t*c^2,1-t*d*c⟩ = lower (-t*c^2/k) := by
  dsimp only
  have hk : |c| ≠ 0 := abs_ne_zero.mpr hc
  constructor <;> ext <;> simp only [mul,upper,lower,diag] <;>
    field_simp [hc,hk] <;> ring

theorem cutoff (E : ℝ) (h : 4 ≤ |E|) : 15/4 ≤ |(-1/E)*(E^2-1)| := by
  have hc : 0 ≤ E^2-1 := by nlinarith [sq_abs E, sq_nonneg (|E|-4)]
  rw [abs_mul, abs_div, abs_neg, abs_one, abs_of_nonneg hc, div_mul_eq_mul_div,
      one_mul, le_div_iff₀ (by linarith : 0 < |E|)]
  nlinarith [sq_abs E, sq_nonneg (|E|-4)]

theorem upper_add (s t : ℝ) : mul (upper s) (upper t) = upper (s+t) := by
  simp [mul,upper,add_comm]
theorem lower_add (s t : ℝ) : mul (lower s) (lower t) = lower (s+t) := by
  simp [mul,lower,add_comm]
theorem integral_pingpong (p q : ℝ) (m : ℤ) (hm : m ≠ 0)
    (hp : 15/4 ≤ |p|) (hq : 15/4 ≤ |q|) :
    (∀ x : ℝ, |x| ≤ 1 → 1 < |m*p+x|) ∧
    (∀ x : ℝ, 1 ≤ |x| → 1+(m:ℝ)*q*x ≠ 0 ∧ |x/(1+(m:ℝ)*q*x)| < 1) := by
  have hm' : (1:ℝ) ≤ |(m:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |m| by have := abs_pos.mpr hm; omega)
  have big (s : ℝ) (hs : 15/4 ≤ |s|) : 15/4 ≤ |(m:ℝ)*s| := by
    rw [abs_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (abs_nonneg s)]
  constructor
  · intro x hx
    have ht := abs_add_le ((m:ℝ)*p+x) (-x)
    rw [add_neg_cancel_right, abs_neg] at ht
    linarith [big p hp]
  · intro x hx
    have ht := abs_add_le (1+(m:ℝ)*q*x) (-1)
    rw [add_comm 1, add_neg_cancel_right, abs_neg, abs_one, abs_mul] at ht
    rw [add_comm ((m:ℝ)*q*x) 1] at ht
    have hd : |x| < |1+(m:ℝ)*q*x| := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (big q hq)) (abs_nonneg x)]
    have hn := lt_of_le_of_lt (abs_nonneg x) hd
    exact ⟨abs_pos.mp hn, by rw [abs_div, div_lt_iff₀ hn, one_mul]; exact hd⟩
theorem equal_magnitudes (t c : ℝ) (hc : c ≠ 0) :
    |(|c| * t)| = |t*c| ∧ |(-t*c^2/|c|)| = |t*c| := by
  have hk : |c| ≠ 0 := abs_ne_zero.mpr hc
  constructor
  · rw [abs_mul, abs_abs, abs_mul, mul_comm]
  · rw [abs_div, abs_mul, abs_neg, abs_pow, abs_abs, abs_mul]
    field_simp [hk]
    <;> ring
#print axioms equal_magnitudes
#print axioms cube_lower_left
#print axioms conjugate_explicit
#print axioms normalized
#print axioms cutoff
#print axioms integral_pingpong
end GWHighEnergy
