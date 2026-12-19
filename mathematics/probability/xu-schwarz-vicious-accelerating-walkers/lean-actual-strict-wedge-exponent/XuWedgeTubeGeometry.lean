import XuWedgeDriver

open Set
namespace XuLargeN

theorem detour_uniform_wedge_margin {m M : ℝ} (hm : 0<m) (hml : m<M) :
    ∃ e>0, ∀ P : ℝ → ℝ×ℝ,
      (∀ t∈Icc (0:ℝ) 1,
        |(P t).1-(detourPath ((m+M)/2) t).1| ≤ e ∧
        |(P t).2-(detourPath ((m+M)/2) t).2| ≤ e) →
      (∀ t∈Icc (0:ℝ) 1, actualSlopeWedge M (P t)) ∧
        ¬ actualSlopeWedge m (P (1/2)) ∧ actualSlopeWedge m (P 1) := by
  let a := (m+M)/2
  let l := Real.exp (-3/2)
  let k := min 1 (min (M-a) (min (a-m) m))
  have ha : 0<a := by dsimp [a]; linarith
  have M0 : 0<M := hm.trans hml
  have hk : 0<k := by dsimp [k,a]; exact lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith) hm))
  have k1 : k≤1 := min_le_left _ _
  have kM : k≤M-a := (min_le_right _ _).trans (min_le_left _ _)
  have km : k≤a-m := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have km' : k≤m := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have l0 : 0<l := Real.exp_pos _
  let e := k*l/(2*(1+m+M))
  have e0 : 0<e := by dsimp [e]; positivity
  have ek : 2*(1+m+M)*e=k*l := by dsimp [e]; field_simp
  have eL : e<l := by
    have H := mul_le_mul_of_nonneg_right k1 l0.le
    nlinarith [mul_pos hm e0,mul_pos M0 e0]
  have eB (b : ℝ) (hb : b ≤ M) : (1+b)*e < k*l := by
    nlinarith [mul_le_mul_of_nonneg_right hb e0.le,mul_pos hm e0,mul_pos M0 e0]
  refine ⟨e,e0,?_⟩
  intro P hp
  have hh (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      l ≤ Real.exp (-3*t/2) ∧
      |(P t).1-Real.exp (-3*t/2)|≤e ∧
      |(P t).2-Real.exp (-3*t/2)*a*detourProfile t|≤e :=
    ⟨Real.exp_le_exp.mpr (by linarith [ht.2]),(hp t ht).1,(hp t ht).2⟩
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨hl,hx,hy⟩ := hh t ht
    have hx' := (abs_le.mp hx).1
    have hpr := detourProfile_range ht
    have hx0 : 0 < (P t).1 := by linarith
    have hy' : |(P t).2| ≤ e + Real.exp (-3*t/2)*a := by
      calc
        _ ≤ |(P t).2-Real.exp (-3*t/2)*a*detourProfile t| +
          |Real.exp (-3*t/2)*a*detourProfile t| := by
            convert abs_add_le ((P t).2-Real.exp (-3*t/2)*a*detourProfile t)
              (Real.exp (-3*t/2)*a*detourProfile t) using 1 <;> ring_nf
        _ ≤ _ := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) hpr.1)]
          exact add_le_add hy (mul_le_of_le_one_right (by positivity) hpr.2)
    have kR : k*l ≤ (M-a)*Real.exp (-3*t/2) :=
      mul_le_mul kM hl l0.le (by linarith)
    exact ⟨hx0,by nlinarith [eB M le_rfl,mul_le_mul_of_nonneg_left hx' M0.le]⟩
  · intro H
    have ht : (1/2:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
    obtain ⟨hl,hx,hy⟩ := hh (1/2) ht
    have hf : detourProfile (1/2)=1 := by norm_num [detourProfile]
    rw [hf,mul_one] at hy
    have y := (abs_le.mp hy).1
    have x := (abs_le.mp hx).2
    have kR : k*l ≤ (a-m)*Real.exp (-3*(1/2:ℝ)/2) :=
      mul_le_mul km hl l0.le (by linarith)
    have hyy := (le_abs_self ((P (1/2)).2)).trans_lt H.2
    nlinarith [eB m hml.le,mul_le_mul_of_nonneg_left x hm.le]
  · have ht : (1:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
    obtain ⟨hl,hx,hy⟩ := hh 1 ht
    have hf : detourProfile 1=0 := by norm_num [detourProfile]
    rw [hf,mul_zero,sub_zero] at hy
    have x := (abs_le.mp hx).1
    have kR : k*l ≤ m*Real.exp (-3*(1:ℝ)/2) := mul_le_mul km' hl l0.le hm.le
    exact ⟨by linarith,by nlinarith [eB m hml.le,mul_le_mul_of_nonneg_left x hm.le]⟩

end XuLargeN
