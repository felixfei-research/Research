import MZFiniteHoeffding
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace MZSample

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def overlap (p q : A → ℝ) (a : A) : ℝ := min (p a) (q a)
noncomputable def residual (p q : A → ℝ) : ℝ := 1-∑ a,overlap p q a
noncomputable def coupling (p q : A → ℝ) (a b : A) : ℝ :=
  (if a=b then overlap p q a else 0) +
    (p a-overlap p q a)*(q b-overlap p q b)/residual p q

theorem residual_eq_left (p q : A → ℝ) (hp : ∑ a,p a=1) :
    (∑ a,(p a-overlap p q a)) = residual p q := by
  simp [residual,Finset.sum_sub_distrib,hp]

theorem residual_eq_right (p q : A → ℝ) (hq : ∑ a,q a=1) :
    (∑ a,(q a-overlap p q a)) = residual p q := by
  simp [residual,Finset.sum_sub_distrib,hq]

theorem residual_nonneg (p q : A → ℝ) (hp : ∑ a,p a=1) : 0≤residual p q := by
  rw [←residual_eq_left p q hp]
  exact Finset.sum_nonneg (fun a _ => sub_nonneg.mpr (min_le_left _ _))

theorem coupling_nonneg (p q : A → ℝ) (hp : ∑ a,p a=1) (hp0 : ∀ a,0≤p a) (hq0 : ∀ a,0≤q a)
    (a b : A) : 0≤coupling p q a b := by
  unfold coupling
  apply add_nonneg
  · split
    · exact le_min (hp0 _) (hq0 _)
    · exact le_rfl
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _)))
      (residual_nonneg p q hp)

theorem coupling_left (p q : A → ℝ) (hp : ∑ a,p a=1) (hq : ∑ a,q a=1) (a : A) :
    (∑ b,coupling p q a b) = p a := by
  have hdiag : (∑ b : A, if a=b then overlap p q a else 0) = overlap p q a := by
    simp [eq_comm]
  unfold coupling
  rw [Finset.sum_add_distrib,hdiag,←Finset.sum_div,←Finset.mul_sum,residual_eq_right p q hq]
  by_cases h : residual p q=0
  · have hc : p a-overlap p q a=0 := by
      have hd : p a-overlap p q a ≤ ∑ b,(p b-overlap p q b) :=
        Finset.single_le_sum (f:=fun b => p b-overlap p q b) (fun b _ => sub_nonneg.mpr (min_le_left _ _)) (Finset.mem_univ a)
      rw [residual_eq_left p q hp,h] at hd
      exact le_antisymm hd (sub_nonneg.mpr (min_le_left _ _))
    simp [h]
    linarith
  · rw [mul_div_cancel_right₀ _ h]
    ring

theorem coupling_transpose (p q : A → ℝ) (a b : A) :
    coupling p q a b = coupling q p b a := by
  by_cases h : a=b
  · subst b
    simp [coupling,overlap,residual,min_comm,mul_comm]
  · simp [coupling,overlap,residual,h,Ne.symm h,min_comm,mul_comm]

theorem coupling_right (p q : A → ℝ) (hp : ∑ a,p a=1) (hq : ∑ a,q a=1) (b : A) :
    (∑ a,coupling p q a b) = q b := by
  simp_rw [coupling_transpose p q]
  exact coupling_left q p hq hp b

theorem coupling_diagonal (p q : A → ℝ) (a : A) : coupling p q a a=overlap p q a := by
  unfold coupling overlap
  rcases le_total (p a) (q a) with h | h
  · simp [min_eq_left h]
  · simp [min_eq_right h]

/-- An exact finite stochastic correction kernel, including rows of zero source mass. -/
noncomputable def correction (p q : A → ℝ) (a b : A) : ℝ :=
  if p a=0 then q b else coupling p q a b/p a

theorem correction_nonneg (p q : A → ℝ) (hp : ∑ a,p a=1) (hp0 : ∀ a,0≤p a) (hq0 : ∀ a,0≤q a)
    (a b : A) : 0≤correction p q a b := by
  unfold correction
  split
  · exact hq0 b
  · exact div_nonneg (coupling_nonneg p q hp hp0 hq0 a b) (hp0 a)

theorem correction_rows (p q : A → ℝ) (hp : ∑ a,p a=1) (hq : ∑ a,q a=1) (a : A) :
    (∑ b,correction p q a b) = 1 := by
  by_cases h : p a=0
  · simp [correction,h,hq]
  · simp only [correction,if_neg h,←Finset.sum_div,coupling_left p q hp hq,div_self h]

theorem correction_exact_joint (p q : A → ℝ) (hp : ∑ a,p a=1) (hq : ∑ a,q a=1)
    (hp0 : ∀ a,0≤p a) (hq0 : ∀ a,0≤q a) (a b : A) :
    p a*correction p q a b = coupling p q a b := by
  by_cases h : p a=0
  · have hc := coupling_nonneg p q hp hp0 hq0 a b
    have hle : coupling p q a b ≤ ∑ b,coupling p q a b :=
      Finset.single_le_sum (fun b _ => coupling_nonneg p q hp hp0 hq0 a b) (Finset.mem_univ b)
    rw [coupling_left p q hp hq,h] at hle
    simp [h,le_antisymm hle hc]
  · rw [correction,if_neg h]
    exact mul_div_cancel₀ _ h

theorem correction_marginal (p q : A → ℝ) (hp : ∑ a,p a=1) (hq : ∑ a,q a=1)
    (hp0 : ∀ a,0≤p a) (hq0 : ∀ a,0≤q a) (b : A) :
    (∑ a,p a*correction p q a b) = q b := by
  simp only [correction_exact_joint p q hp hq hp0 hq0,coupling_right p q hp hq]

theorem correction_mismatch (p q : A → ℝ) (hp : ∑ a,p a=1) (hq : ∑ a,q a=1)
    (hp0 : ∀ a,0≤p a) (hq0 : ∀ a,0≤q a) :
    (∑ a,p a*(1-correction p q a a)) = (∑ a, |p a-q a|)/2 := by
  have h (a : A) : p a+q a-2*overlap p q a=|p a-q a| := by
    unfold overlap
    rcases le_total (p a) (q a) with hh | hh
    · rw [min_eq_left hh,abs_of_nonpos (sub_nonpos.mpr hh)]
      ring
    · rw [min_eq_right hh,abs_of_nonneg (sub_nonneg.mpr hh)]
      ring
  simp only [mul_sub,mul_one,correction_exact_joint p q hp hq hp0 hq0,coupling_diagonal,
    Finset.sum_sub_distrib,hp]
  simp_rw [←h,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hp,hq]
  ring

end MZSample
