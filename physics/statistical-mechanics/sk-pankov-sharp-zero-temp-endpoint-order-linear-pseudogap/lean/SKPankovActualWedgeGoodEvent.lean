import SKPankovActualHeatScaleDriftBudget

/-! On the original Brownian small-oscillation event, the inverse path
stays within [3x/4,5x/4]. The original concavity and bounded magnetization
already give a sufficiently sharp Jacobian bound A(y)≤1/|y|, so the
Gaussian tail bound is not necessary for this step. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_wedge_inverse_path_heat_displacement
    (γ W Y : ℝ → ℝ) (m : ℝ → ℝ → ℝ)
    (s t x : ℝ) (hst : s≤t) (hx : 0<x)
    (hγ : IntervalIntegrable γ volume s t) (hNN : ∀ r,0≤γ r)
    (hM : ∀ r y, |m r y|≤1)
    (hB : ContinuousOn (fun r=>γ r*m r (Y r)) (Icc s t))
    (hEq : ∀ r∈Icc s t,Y r=x-(W t-W r)-∫ v in r..t,γ v*m v (Y v))
    (hBudget : (∫ r in s..t,γ r)≤x/8) :
    ∀ r∈Icc s t,|Y r-x|≤|W t-W r|+x/8 := by
  intro r hr
  have hγrt : IntervalIntegrable γ volume r t := hγ.mono_set (by
    rw [uIcc_of_le hr.2,uIcc_of_le hst]; exact Icc_subset_Icc_left hr.1)
  have hγsr : IntervalIntegrable γ volume s r := hγ.mono_set (by
    rw [uIcc_of_le hr.1,uIcc_of_le hst]; exact Icc_subset_Icc_right hr.2)
  have hγL : (∫ v in r..t,γ v)≤x/8 := by
    have h := intervalIntegral.integral_add_adjacent_intervals hγsr hγrt
    have hN : 0≤(∫ v in s..r,γ v) := intervalIntegral.integral_nonneg_of_forall hr.1 hNN
    linarith only [h,hN,hBudget]
  let b (r y : ℝ) := γ r*m r y
  have hBnd (v : ℝ) (_ : v∈Icc r t) : |b v (Y v)|≤γ v := by
    rw [show b v (Y v)=γ v*m v (Y v) by rfl,abs_mul,abs_of_nonneg (hNN v)]
    exact mul_le_of_le_one_right (hNN v) (hM _ _)
  have he := actual_inverse_path_displacement b γ W Y r t x hr.2
    ((hB.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2)
    hγrt hBnd (hEq r hr)
  linarith only [he,hγL]

theorem actual_wedge_good_event_jacobian
    (γ W Y : ℝ → ℝ) (m A : ℝ → ℝ → ℝ)
    (s t x : ℝ) (hst : s≤t) (hx : 0<x)
    (hγ : IntervalIntegrable γ volume s t) (hNN : ∀ r,0≤γ r)
    (hM : ∀ r y, |m r y|≤1) (hm0 : ∀ r,m r 0=0)
    (hEven : ∀ r y,A r (-y)=A r y) (hANN : ∀ r y,0≤A r y)
    (hConc : ∀ r,ConcaveOn ℝ (Ici 0) (m r))
    (hDeriv : ∀ r y,HasDerivAt (m r) (A r y) y)
    (hB : ContinuousOn (fun r=>γ r*m r (Y r)) (Icc s t))
    (hD : IntervalIntegrable (fun r=>γ r*A r (Y r)) volume s t)
    (hEq : ∀ r∈Icc s t,Y r=x-(W t-W r)-∫ v in r..t,γ v*m v (Y v))
    (hBudget : (∫ r in s..t,γ r)≤x/8)
    (hGood : ∀ r∈Icc s t,|W t-W r|≤x/8) :
    (∀ r∈Icc s t,3*x/4≤Y r ∧ Y r≤5*x/4) ∧
      0≤(∫ r in s..t,γ r*A r (Y r)) ∧ (∫ r in s..t,γ r*A r (Y r))≤1/4 := by
  have hd := actual_wedge_inverse_path_heat_displacement γ W Y m s t x hst hx hγ hNN hM hB hEq hBudget
  have hY (r : ℝ) (hr : r∈Icc s t) : 3*x/4≤Y r ∧ Y r≤5*x/4 := by
    have h := hd r hr
    have hh := hGood r hr
    have h₁ := le_abs_self (Y r-x)
    have h₂ := neg_le_abs (Y r-x)
    constructor <;> linarith only [h,hh,h₁,h₂]
  have hA (r : ℝ) (hr : r∈Icc s t) : A r (Y r)≤2/x := by
    have hy : 0<Y r := by linarith only [hx,(hY r hr).1]
    have h := actual_magnetization_derivative_away_zero (m r) (A r) (hm0 r)
      (fun y=>(le_abs_self _).trans (hM _ _)) (hEven r) (hConc r) (hDeriv r) (Y r) hy.ne'
    rw [abs_of_pos hy] at h
    refine h.trans ?_
    apply (div_le_div_iff₀ hy hx).mpr
    linarith only [(hY r hr).1,hx]
  refine ⟨hY,intervalIntegral.integral_nonneg_of_forall hst (fun r=>mul_nonneg (hNN r) (hANN _ _)),?_⟩
  calc
    _ ≤ ∫ r in s..t,(2/x)*γ r := intervalIntegral.integral_mono_on hst hD (hγ.const_mul _)
      (fun r hr=>by rw [mul_comm (2/x)]; exact mul_le_mul_of_nonneg_left (hA r hr) (hNN r))
    _ = (2/x)*(∫ r in s..t,γ r) := intervalIntegral.integral_const_mul _ _
    _ ≤ (2/x)*(x/8) := mul_le_mul_of_nonneg_left hBudget (by positivity)
    _ = _ := by field_simp; ring

#print axioms actual_wedge_inverse_path_heat_displacement
#print axioms actual_wedge_good_event_jacobian

end
end SKPankov
