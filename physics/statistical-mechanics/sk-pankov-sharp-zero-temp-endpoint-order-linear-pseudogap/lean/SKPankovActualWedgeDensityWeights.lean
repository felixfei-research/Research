import SKPankovActualWedgeGoodEvent

/-! Upper and lower bounds for the original inverse-density random
weight at the exact scale h=kx. The lower bound is on the actual
small-oscillation Brownian event, not on an assumed density profile. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_wedge_density_upper_weight
    (γ W Y : ℝ → ℝ) (m A : ℝ → ℝ → ℝ)
    (s t x k : ℝ) (hst : s≤t) (hx : 0<x) (hk : 0<k)
    (hγ : IntervalIntegrable γ volume s t) (hNN : ∀ r,0≤γ r)
    (hM : ∀ r y,|m r y|≤1) (hANN : ∀ r y,0≤A r y)
    (hB : ContinuousOn (fun r=>γ r*m r (Y r)) (Icc s t))
    (hEq : ∀ r∈Icc s t,Y r=x-(W t-W r)-∫ v in r..t,γ v*m v (Y v))
    (hBudget : (∫ r in s..t,γ r)≤x/8)
    (p : ℝ → ℝ) (hp : ∀ y,0≤p y) (U a : ℝ) (hU : 0≤U) (ha : 0≤a)
    (hUpper : ∀ y,p y≤U*(k*x)*Real.exp (a*|y|/(k*x))) :
    0≤p (Y s)*Real.exp (-(∫ r in s..t,γ r*A r (Y r))) ∧
      p (Y s)*Real.exp (-(∫ r in s..t,γ r*A r (Y r)))≤
        (U*(k*x)*Real.exp (9*a/(8*k)))*Real.exp (a*|W t-W s|/(k*x)) := by
  have hd := actual_wedge_inverse_path_heat_displacement γ W Y m s t x hst hx hγ hNN hM hB hEq hBudget
    s ⟨le_rfl,hst⟩
  have hYY := abs_add_le (Y s-x) x
  rw [sub_add_cancel,abs_of_pos hx] at hYY
  have hAbs : |Y s|≤9*x/8+|W t-W s| := by linarith only [hd,hYY]
  have hScale : 0<k*x := mul_pos hk hx
  have hExp : a*|Y s|/(k*x)≤9*a/(8*k)+a*|W t-W s|/(k*x) := by
    calc
      _ ≤ a*(9*x/8+|W t-W s|)/(k*x) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAbs ha) hScale.le
      _ = _ := by field_simp <;> ring
  have hP : p (Y s)≤(U*(k*x)*Real.exp (9*a/(8*k)))*Real.exp (a*|W t-W s|/(k*x)) := by
    calc
      _ ≤ U*(k*x)*Real.exp (a*|Y s|/(k*x)) := hUpper _
      _ ≤ U*(k*x)*Real.exp (9*a/(8*k)+a*|W t-W s|/(k*x)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (mul_nonneg hU hScale.le)
      _ = _ := by rw [Real.exp_add]; ring
  have hJ : 0≤(∫ r in s..t,γ r*A r (Y r)) :=
    intervalIntegral.integral_nonneg_of_forall hst (fun r=>mul_nonneg (hNN r) (hANN _ _))
  have hE : Real.exp (-(∫ r in s..t,γ r*A r (Y r)))≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hJ)
  exact ⟨mul_nonneg (hp _) (Real.exp_pos _).le,(mul_le_of_le_one_right (hp _) hE).trans hP⟩

theorem actual_wedge_good_event_lower_weight
    (γ W Y : ℝ → ℝ) (m A : ℝ → ℝ → ℝ)
    (s t x k : ℝ) (hst : s≤t) (hx : 0<x) (hk : 0<k)
    (hγ : IntervalIntegrable γ volume s t) (hNN : ∀ r,0≤γ r)
    (hM : ∀ r y,|m r y|≤1) (hm0 : ∀ r,m r 0=0)
    (hEven : ∀ r y,A r (-y)=A r y) (hANN : ∀ r y,0≤A r y)
    (hConc : ∀ r,ConcaveOn ℝ (Ici 0) (m r))
    (hDeriv : ∀ r y,HasDerivAt (m r) (A r y) y)
    (hB : ContinuousOn (fun r=>γ r*m r (Y r)) (Icc s t))
    (hD : IntervalIntegrable (fun r=>γ r*A r (Y r)) volume s t)
    (hEq : ∀ r∈Icc s t,Y r=x-(W t-W r)-∫ v in r..t,γ v*m v (Y v))
    (hBudget : (∫ r in s..t,γ r)≤x/8)
    (hGood : ∀ r∈Icc s t,|W t-W r|≤x/8)
    (p : ℝ → ℝ) (L : ℝ) (hL : 0≤L)
    (hLower : ∀ y,|y|≤(5/(4*k))*(k*x) → L*(k*x)≤p y) :
    L*(k*x)*Real.exp (-(1/4:ℝ)) ≤
      p (Y s)*Real.exp (-(∫ r in s..t,γ r*A r (Y r))) := by
  obtain ⟨hY,hJ₀,hJ⟩ := actual_wedge_good_event_jacobian γ W Y m A s t x hst hx hγ hNN
    hM hm0 hEven hANN hConc hDeriv hB hD hEq hBudget hGood
  have hy := hY s ⟨le_rfl,hst⟩
  have hypos : 0<Y s := by linarith only [hy.1,hx]
  have hAbs : |Y s|≤(5/(4*k))*(k*x) := by
    rw [abs_of_pos hypos,show (5/(4*k))*(k*x)=5*x/4 by field_simp <;> ring]
    exact hy.2
  have hE : Real.exp (-(1/4:ℝ))≤Real.exp (-(∫ r in s..t,γ r*A r (Y r))) :=
    Real.exp_le_exp.mpr (neg_le_neg hJ)
  have hP := hLower _ hAbs
  calc
    _ ≤ L*(k*x)*Real.exp (-(∫ r in s..t,γ r*A r (Y r))) :=
      mul_le_mul_of_nonneg_left hE (mul_nonneg hL (mul_pos hk hx).le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le

#print axioms actual_wedge_density_upper_weight
#print axioms actual_wedge_good_event_lower_weight

end
end SKPankov
