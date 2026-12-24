import SKPankovActualThirdDerivativeFiniteDifference

/-! Derive the original Gaussian tail for the actual third spatial
derivative from the magnetization heat-barrier tail and a fourth
derivative bound, by the literal finite-difference argument. -/

open Set Filter MeasureTheory
open scoped Topology

namespace SKPankov
noncomputable section

theorem actual_derivative_parity
    (f f' : ℝ→ℝ) (e : ℝ) (hf : ∀ x,f (-x)=e*f x)
    (hD : ∀ x,HasDerivAt f (f' x) x) :
    ∀ x,f' (-x)= -e*f' x := by
  intro x
  have h₁ : HasDerivAt (fun y=>f (-y)) (f' (-x)*(-1)) x := by
    simpa only [Function.comp_def] using (hD (-x)).comp x (hasDerivAt_id x).neg
  have he : (fun y=>f (-y))=(fun y=>e*f y) := funext hf
  rw [he] at h₁
  have h₂ := (hD x).const_mul e
  have h := h₁.unique h₂
  linarith only [h]

theorem actual_third_derivative_gaussian_of_value_tail
    (f f₁ f₂ f₃ f₄ : ℝ→ℝ) (R β C : ℝ) (hR : 0≤R) (hβ : 0<β) (hC : 0≤C)
    (hOdd : ∀ x,f (-x)= -f x)
    (hD₁ : ∀ r,HasDerivAt f (f₁ r) r)
    (hD₂ : ∀ r,HasDerivAt f₁ (f₂ r) r)
    (hD₃ : ∀ r,HasDerivAt f₂ (f₃ r) r)
    (hD₄ : ∀ r,HasDerivAt f₃ (f₄ r) r)
    (hTail : ∀ x,0≤x→|f x-1|≤R*Real.exp (-β*x^2))
    (hF₄ : ∀ x,|f₄ x|≤C) :
    ∀ x,|f₃ x|≤(8*R+3*C)*Real.exp (-(β/4)*x^2) := by
  have hf₁ : ∀ x,f₁ (-x)=f₁ x := by
    intro x
    have h := actual_derivative_parity f f₁ (-1) (fun x=>by simpa using hOdd x) hD₁ x
    simpa using h
  have hf₂ : ∀ x,f₂ (-x)= -f₂ x := by
    intro x
    have h := actual_derivative_parity f₁ f₂ 1 (fun x=>by simpa using hf₁ x) hD₂ x
    simpa using h
  have hf₃ : ∀ x,f₃ (-x)=f₃ x := by
    intro x
    have h := actual_derivative_parity f₂ f₃ (-1) (fun x=>by simpa using hf₂ x) hD₃ x
    simpa using h
  have hPositive (x : ℝ) (hx : 0≤x) : |f₃ x|≤(8*R+3*C)*Real.exp (-(β/4)*x^2) := by
    let h := Real.exp (-(β/4)*x^2)
    let M := R*Real.exp (-β*x^2)
    have hh : 0<h := Real.exp_pos _
    have hLoc (r : ℝ) (hr : r∈Icc x (x+3*h)) : |f r-1|≤M := by
      have hr₀ : 0≤r := hx.trans hr.1
      have hp : x^2≤r^2 := (sq_le_sq₀ hx hr₀).mpr hr.1
      have he : -β*r^2≤ -β*x^2 := mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr hβ.le)
      exact (hTail r hr₀).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hR)
    have hBound := actual_third_derivative_difference_bound f f₁ f₂ f₃ f₄ x h 1 M C hh hC
      hD₁ hD₂ hD₃ hD₄ hLoc (fun r _=>hF₄ r)
    have hPower : M=R*h^4 := by
      dsimp [M,h]
      rw [← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [hPower] at hBound
    have he : 8*(R*h^4)/h^3+3*h*C=(8*R+3*C)*h := by
      field_simp [hh.ne'] <;> ring
    rw [he] at hBound
    exact hBound
  intro x
  rcases le_or_gt 0 x with hx|hx
  · exact hPositive x hx
  · have h := hPositive (-x) (neg_nonneg.mpr hx.le)
    simpa only [hf₃,neg_sq] using h

theorem actual_scaled_third_derivative_gaussian_from_heat_and_uniform_fourth
    (m A B D₃ D₄ : ℝ→ℝ) (s R β C : ℝ) (hs : 0<s) (hR : 0≤R) (hβ : 0<β) (hC : 0≤C)
    (hOdd : ∀ x,m (-x)= -m x) (hBound : ∀ x,|m x|≤1) (hPos : ∀ x,0≤x→0≤m x)
    (hD₁ : ∀ r,HasDerivAt m (A r) r) (hD₂ : ∀ r,HasDerivAt A (B r) r)
    (hD₃ : ∀ r,HasDerivAt B (D₃ r) r) (hD₄ : ∀ r,HasDerivAt D₃ (D₄ r) r)
    (hHeat : ∀ x,1-(m x)^2≤R*Real.exp (-β*(x/s)^2))
    (hFour : ∀ x,|D₄ x|≤C/s^4) :
    ∀ x,|D₃ x|≤(8*R+3*C)/s^3*Real.exp (-(β/4)*(x/s)^2) := by
  let f (y : ℝ) := m (s*y)
  let f₁ (y : ℝ) := s*A (s*y)
  let f₂ (y : ℝ) := s^2*B (s*y)
  let f₃ (y : ℝ) := s^3*D₃ (s*y)
  let f₄ (y : ℝ) := s^4*D₄ (s*y)
  have hScale (x : ℝ) : HasDerivAt (fun y=>s*y) s x := by
    simpa only [mul_one] using (hasDerivAt_id x).const_mul s
  have hf₁ (x : ℝ) : HasDerivAt f (f₁ x) x := by
    convert (hD₁ (s*x)).comp x (hScale x) using 1
    dsimp [f₁]; ring
  have hf₂ (x : ℝ) : HasDerivAt f₁ (f₂ x) x := by
    convert ((hD₂ (s*x)).comp x (hScale x)).const_mul s using 1
    dsimp [f₂]; ring
  have hf₃ (x : ℝ) : HasDerivAt f₂ (f₃ x) x := by
    convert ((hD₃ (s*x)).comp x (hScale x)).const_mul (s^2) using 1
    dsimp [f₃]; ring
  have hf₄ (x : ℝ) : HasDerivAt f₃ (f₄ x) x := by
    convert ((hD₄ (s*x)).comp x (hScale x)).const_mul (s^3) using 1
    dsimp [f₄]; ring
  have hfOdd (y : ℝ) : f (-y)= -f y := by dsimp [f]; rw [mul_neg,hOdd]
  have hFT (y : ℝ) (hy : 0≤y) : |f y-1|≤R*Real.exp (-β*y^2) := by
    have hp := hPos (s*y) (mul_nonneg hs.le hy)
    have hb := (le_abs_self _).trans (hBound (s*y))
    have h := hHeat (s*y)
    rw [show s*y/s=y by field_simp] at h
    dsimp [f]
    rw [abs_of_nonpos (sub_nonpos.mpr hb)]
    nlinarith only [h,hp,hb,mul_nonneg hp (sub_nonneg.mpr hb)]
  have hF₄ (y : ℝ) : |f₄ y|≤C := by
    dsimp [f₄]
    rw [abs_mul,abs_of_nonneg (pow_pos hs 4).le]
    calc
      _ ≤ s^4*(C/s^4) := mul_le_mul_of_nonneg_left (hFour (s*y)) (pow_pos hs 4).le
      _ = _ := by field_simp
  intro x
  have h := actual_third_derivative_gaussian_of_value_tail f f₁ f₂ f₃ f₄ R β C hR hβ hC
    hfOdd hf₁ hf₂ hf₃ hf₄ hFT hF₄ (x/s)
  dsimp [f₃] at h
  rw [show s*(x/s)=x by field_simp,abs_mul,abs_of_nonneg (pow_pos hs 3).le] at h
  -- Divide the exact scale in the third derivative.
  have hs₃ : 0<s^3 := pow_pos hs _
  have h' : |D₃ x|≤((8*R+3*C)*Real.exp (-(β/4)*(x/s)^2))/s^3 :=
    (le_div_iff₀ hs₃).mpr (by linarith only [h])
  convert h' using 1 <;> ring

#print axioms actual_derivative_parity
#print axioms actual_third_derivative_gaussian_of_value_tail
#print axioms actual_scaled_third_derivative_gaussian_from_heat_and_uniform_fourth

end
end SKPankov
