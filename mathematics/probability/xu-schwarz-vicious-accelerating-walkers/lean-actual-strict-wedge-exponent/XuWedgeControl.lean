import XuKineticIdentify

open Set
namespace XuLargeN

def actualSlopeWedge (m : ℝ) (z : ℝ×ℝ) : Prop := 0 < z.1 ∧ |z.2| < m*z.1

noncomputable def detourProfile (t : ℝ) : ℝ := 16*(t*(1-t))^2
noncomputable def detourCoordinate (a t : ℝ) : ℝ := Real.exp (-3*t/2)*a*detourProfile t
noncomputable def detourPath (a t : ℝ) : ℝ×ℝ := (Real.exp (-3*t/2),detourCoordinate a t)

theorem detourProfile_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ detourProfile t ∧ detourProfile t ≤ 1 := by
  have h0 : 0≤t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have h1 : t*(1-t)≤1/4 := by nlinarith [sq_nonneg (t-1/2)]
  unfold detourProfile
  constructor
  · positivity
  · nlinarith [pow_le_pow_left₀ h0 h1 2]

theorem detour_exact_wedges {m M : ℝ} (hm : 0<m) (hml : m<M) :
    let a := (m+M)/2
    (∀ t∈Icc (0:ℝ) 1, actualSlopeWedge M (detourPath a t)) ∧
    ¬ actualSlopeWedge m (detourPath a (1/2)) ∧
    actualSlopeWedge m (detourPath a 0) ∧ actualSlopeWedge m (detourPath a 1) := by
  let a := (m+M)/2
  have ha : 0<a := by dsimp [a]; linarith
  have haM : a<M := by dsimp [a]; linarith
  have hma : m<a := by dsimp [a]; linarith
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    have h := detourProfile_range ht
    have hE := Real.exp_pos (-3*t/2)
    refine ⟨hE,?_⟩
    change |Real.exp (-3*t/2)*a*detourProfile t|<M*Real.exp (-3*t/2)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hE.le ha.le) h.1)]
    exact (mul_le_of_le_one_right (by positivity) h.2).trans_lt (by nlinarith [mul_lt_mul_of_pos_left haM hE])
  · intro H
    have hE := Real.exp_pos (-3*(1/2:ℝ)/2)
    have hP : detourProfile (1/2)=1 := by norm_num [detourProfile]
    have h2 := H.2
    change |Real.exp (-3*(1/2:ℝ)/2)*a*detourProfile (1/2)| < m*Real.exp (-3*(1/2:ℝ)/2) at h2
    rw [hP,mul_one,abs_of_nonneg (by positivity)] at h2
    nlinarith [mul_lt_mul_of_pos_left hma hE]
  · simp [actualSlopeWedge,detourPath,detourCoordinate,detourProfile,hm]
  · simp [actualSlopeWedge,detourPath,detourCoordinate,detourProfile,hm,Real.exp_pos]

end XuLargeN
