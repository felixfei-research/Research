import VortexActualProfile

namespace Vortex
noncomputable section

/-- Positive semidefiniteness test for the symmetric two-dimensional matrix
in the actual exterior and Schur comparisons. -/
theorem two_by_two_nonnegative (A B C x y : ℝ) (hA : 0 < A) (hdet : 0 ≤ A*C-B^2) :
    0 ≤ A*x^2+2*B*x*y+C*y^2 := by
  have h : A*(A*x^2+2*B*x*y+C*y^2) = (A*x+B*y)^2+(A*C-B^2)*y^2 := by ring
  have hpos : 0 ≤ (A*x+B*y)^2+(A*C-B^2)*y^2 := by positivity
  by_contra! hh
  have hneg := mul_neg_of_pos_of_neg hA hh
  linarith

/-- The actual exterior amplitude/phase matrix after dividing by F²
dominates σ m² times the identity, given the exact physical lower profile. -/
theorem actual_exterior_matrix (n m B σ x y : ℝ)
    (hn : 0 < n) (hm : 0 < m) (hB : 0 ≤ B) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (h : 2 ≤ B*(1-σ)) :
    σ*m^2*(x^2+y^2) ≤
      (m^2+2*n^2*B)*x^2-4*n*m*x*y+m^2*y^2 := by
  let A := (1-σ)*m^2+2*n^2*B
  let C := (1-σ)*m^2
  have hσp : 0 < 1-σ := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hd : 0 ≤ A*C-(-2*n*m)^2 := by
    have he : A*C-(-2*n*m)^2 =
        ((1-σ)*m^2)^2+2*n^2*m^2*(B*(1-σ)-2) := by dsimp [A,C]; ring
    rw [he]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr h))
  have hv := two_by_two_nonnegative A (-2*n*m) C x y hA hd
  dsimp [A,C] at hv
  linarith

/-- Actual lower bound on the middle-range divided vortex matrix. Here r=s²,
a2=a², B=s²F², W is the rational defect budget. This is a pointwise
quadratic-form implication, not a spectral counting input. -/
theorem actual_middle_matrix (r a2 B W μ x y : ℝ)
    (hra : a2 ≤ r) (hB : r-1-W ≤ B) :
    ((1-μ)^2+a2-2-2*W)*x^2+2*(a2-1-W)*x*y+
      ((1+μ)^2+a2-2-2*W)*y^2 ≤
    ((1-μ)^2-r+2*B)*x^2+2*B*x*y+
      ((1+μ)^2-r+2*B)*y^2 := by
  have h1 : 0 ≤ r-a2 := sub_nonneg.mpr hra
  have h2 : 0 ≤ B-r+1+W := by linarith
  have h3 : 0 ≤ 2*x^2+2*y^2+2*x*y := by nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  have hpos := add_nonneg (mul_nonneg h1 (sq_nonneg (x+y))) (mul_nonneg h2 h3)
  nlinarith only [hpos]

/-- The actual origin positive supersolution leaves a nonnegative scalar
potential remainder for the whole origin cell ρ≤1/2. -/
theorem actual_origin_potential_remainder (q x : ℝ) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/4) :
    0 ≤ x-x^2/(q+1)^2 := by
  have hp : 0 < (q+1)^2 := by positivity
  have h1 : x ≤ (q+1)^2 := by nlinarith [sq_nonneg q]
  have h2 := mul_le_mul_of_nonneg_left h1 hx
  have h3 := (div_le_iff₀ hp).mpr (show x^2 ≤ x*(q+1)^2 by simpa [pow_two] using h2)
  linarith

-- Exact Schur bound for the finite certificate. The actual residual quadratic is ΓV(ΓI+V)⁻¹.
set_option maxHeartbeats 500000 in
theorem actual_cell_schur (a b c Γ l₁ l₂ w₁ w₂ : ℝ)
    (ha : 0 < Γ+a) (hd : 0 < (Γ+a)*(Γ+c)-b^2) :
    let A := Γ+a
    let C := Γ+c
    let Δ := A*C-b^2
    let W₁₁ := Γ*(a*C-b^2)/Δ
    let W₁₂ := Γ^2*b/Δ
    let W₂₂ := Γ*(c*A-b^2)/Δ
    W₁₁*l₁^2+2*W₁₂*l₁*l₂+W₂₂*l₂^2 ≤
      Γ*(w₁^2+w₂^2)+a*(l₁+w₁)^2+2*b*(l₁+w₁)*(l₂+w₂)+c*(l₂+w₂)^2 := by
  dsimp
  let A := Γ+a
  let C := Γ+c
  let Δ := A*C-b^2
  let z₁ := w₁+((a*C-b^2)*l₁+Γ*b*l₂)/Δ
  let z₂ := w₂+(Γ*b*l₁+(c*A-b^2)*l₂)/Δ
  have hz := two_by_two_nonnegative A b C z₁ z₂ ha hd.le
  have hΔ : Δ ≠ 0 := by exact ne_of_gt hd
  have eq : A*z₁^2+2*b*z₁*z₂+C*z₂^2 =
      Γ*(w₁^2+w₂^2)+a*(l₁+w₁)^2+2*b*(l₁+w₁)*(l₂+w₂)+c*(l₂+w₂)^2 -
      (Γ*(a*C-b^2)/Δ*l₁^2+2*(Γ^2*b/Δ)*l₁*l₂+Γ*(c*A-b^2)/Δ*l₂^2) := by
    dsimp [z₁,z₂]
    field_simp [hΔ]
    dsimp [Δ,A,C]
    ring
  rw [eq] at hz
  dsimp [Δ,A,C] at hz
  linarith

/-- Exact arithmetic at the uniform end, with upper coefficients from the
independently reproducible rational bin certificate. -/
theorem actual_uniform_tally_closes (n : ℝ) (hn : 180 ≤ n) :
    (844200/1000000)*n^2+(23011430/1000000)*n+136 < n*(n-1) := by
  let d := n-180
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have eq : n*(n-1)-((844200/1000000)*n^2+(23011430/1000000)*n+136) =
    (155800/1000000)*d^2+(32076570/1000000)*d+ (589862600/1000000) := by dsimp [d]; ring
  -- The exact constant is supplied by the polynomial identity above.
  have hp : 0 < (155800/1000000:ℝ)*d^2+(32076570/1000000)*d+ (589862600/1000000) := by positivity
  linarith

#print axioms Vortex.two_by_two_nonnegative
#print axioms Vortex.actual_exterior_matrix
#print axioms Vortex.actual_middle_matrix
#print axioms Vortex.actual_origin_potential_remainder
#print axioms Vortex.actual_cell_schur
#print axioms Vortex.actual_uniform_tally_closes
end
end Vortex
