import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
namespace CDBipartite

def SphereQuartic (x y z : ℝ) : Prop := x^2+y^2+z^2=3
def q (x : ℝ) : ℝ := x^2-1
def H (x y z : ℝ) : ℝ := (1+x)*(1+y)*(1+z)*(x+y+z-1)
def separator (t x y z : ℝ) : ℝ := H x y z+q x*q y+(q y-t*q x)^2

theorem sphere_q_sum {x y z : ℝ} (h : SphereQuartic x y z) :
    q x+q y+q z=0 := by unfold SphereQuartic at h; unfold q; linarith

theorem sphere_pair_product {x y z : ℝ} (h : SphereQuartic x y z) :
    H x y z+q x*q y=(1+x)*(1+y)*(x+z)*(y+z) := by
  unfold H q
  have he : (1+z)*(x+y+z-1)+(x-1)*(y-1)=(x+z)*(y+z) := by ring
  calc
    _ = (1+x)*(1+y)*((1+z)*(x+y+z-1)+(x-1)*(y-1)) := by ring
    _ = _ := by rw [he]; ring

theorem signed_factor_nonneg {x z : ℝ} (hx : 0≤q x) (hz : q z≤0) :
    0≤(1+x)*(x+z) := by
  unfold q at hx hz
  have hz₁ : -1≤z ∧ z≤1 := by
    constructor <;> nlinarith [sq_nonneg (z+1),sq_nonneg (z-1)]
  by_cases h : 0≤x
  · have hx₁ : 1≤x := by nlinarith [sq_nonneg (x-1)]
    exact mul_nonneg (by linarith) (by linarith [hz₁.1])
  · have hx₁ : x≤ -1 := by nlinarith [sq_nonneg (x+1)]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hz₁.2])

theorem sphere_pair_nonneg_pos {x y z : ℝ} (h : SphereQuartic x y z)
    (hx : 0≤q x) (hy : 0≤q y) :
    0≤H x y z+q x*q y := by
  have hz : q z≤0 := by linarith [sphere_q_sum h]
  rw [sphere_pair_product h,show (1+x)*(1+y)*(x+z)*(y+z)=((1+x)*(x+z))*((1+y)*(y+z)) by ring]
  exact mul_nonneg (signed_factor_nonneg hx hz) (signed_factor_nonneg hy hz)

theorem sphere_pair_nonneg_neg {x y z : ℝ} (h : SphereQuartic x y z)
    (hx : q x≤0) (hy : q y≤0) :
    0≤H x y z+q x*q y := by
  have hz : 0≤q z := by linarith [sphere_q_sum h]
  unfold q at hx hy hz
  have hx₁ : -1≤x ∧ x≤1 := by constructor <;> nlinarith
  have hy₁ : -1≤y ∧ y≤1 := by constructor <;> nlinarith
  have hf : 0≤(1+x)*(1+y) := mul_nonneg (by linarith [hx₁.1]) (by linarith [hy₁.1])
  have hg : 0≤(x+z)*(y+z) := by
    by_cases hZ : 0≤z
    · have hZ' : 1≤z := by nlinarith
      exact mul_nonneg (by linarith [hx₁.1]) (by linarith [hy₁.1])
    · have hZ' : z≤ -1 := by nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx₁.2]) (by linarith [hy₁.2])
  rw [sphere_pair_product h,mul_assoc ((1+x)*(1+y))]
  exact mul_nonneg hf hg

theorem sphere_pair_nonneg {x y z : ℝ} (h : SphereQuartic x y z) (hxy : 0≤q x*q y) :
    0≤H x y z+q x*q y := by
  by_cases hx : q x=0
  · by_cases hy : 0≤q y
    · exact sphere_pair_nonneg_pos h hx.ge hy
    · exact sphere_pair_nonneg_neg h hx.le (le_of_not_ge hy)
  · by_cases hp : 0<q x
    · exact sphere_pair_nonneg_pos h hp.le (nonneg_of_mul_nonneg_right hxy hp)
    · have hn : q x<0 := lt_of_le_of_ne (le_of_not_gt hp) hx
      exact sphere_pair_nonneg_neg h hn.le (nonpos_of_mul_nonneg_left (by simpa [mul_comm] using hxy) hn)

theorem separator_nonnegative {t x y z : ℝ} (ht : 1≤t) (h : SphereQuartic x y z) :
    0≤separator t x y z := by
  unfold separator
  by_cases hxy : 0≤q x*q y
  · exact add_nonneg (sphere_pair_nonneg h hxy) (sq_nonneg _)
  have hxy' := lt_of_not_ge hxy
  have hsum := sphere_q_sum h
  have hs : 0≤q x*q z ∨ 0≤q y*q z := by
    by_contra! hh
    have he : 0≤(q x*q z)*(q y*q z) := mul_nonneg_of_nonpos_of_nonpos hh.1.le hh.2.le
    have hp : 0<q z^2 := sq_pos_of_ne_zero (fun e=>by simp [e] at hh)
    have hm := mul_neg_of_neg_of_pos hxy' hp
    rw [show q x*q y*q z^2=(q x*q z)*(q y*q z) by ring] at hm
    exact not_lt_of_ge he hm
  have hsq₁ : q x^2 ≤ (q y-t*q x)^2 := by
    have h1 := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (q x))
    have h2 := mul_nonneg (add_nonneg (by linarith : 0≤t) zero_le_one) h1
    have h3 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤t) hxy'.le
    nlinarith [sq_nonneg (q y)]
  have hsq₂ : q y^2≤(q y-t*q x)^2 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤t) hxy'.le
    have h2 := sq_nonneg (t*q x)
    nlinarith
  rcases hs with h | h'
  · have hX : SphereQuartic x z y := by unfold SphereQuartic at *; linarith
    have hA := sphere_pair_nonneg hX h
    rw [show H x z y=H x y z by unfold H; ring] at hA
    have he : q z= -q x-q y := by linarith
    rw [he] at hA
    nlinarith [sq_nonneg (q x+q y)]
  · have hX : SphereQuartic y z x := by unfold SphereQuartic at *; linarith
    have hA := sphere_pair_nonneg hX h'
    rw [show H y z x=H x y z by unfold H; ring] at hA
    have he : q z= -q x-q y := by linarith
    rw [he] at hA
    nlinarith [sq_nonneg (q x+q y)]

#print axioms separator_nonnegative
end CDBipartite
