import GinibreWall
open Set MeasureTheory
open scoped Real ComplexConjugate
noncomputable section
namespace SphericalCap

def betaCoord (x : ℝ) : ℝ := x / (1+x)
def cap (n : ℕ) (a b : ℝ) : ℝ := (max b (n : ℝ)⁻¹) ^ (-a)
def chartWeight (n : ℕ) (z : ℂ) : ℝ := (1+‖z‖^2)⁻¹ ^ (n+1)
def betaKernel (n j : ℕ) (b : ℝ) : ℝ := b^j * (1-b)^(n-j-1)

theorem betaCoord_hasDerivAt {x : ℝ} (hx : x ≠ -1) :
    HasDerivAt betaCoord ((1+x)⁻¹ ^ 2) x := by
  have h : 1+x ≠ 0 := by intro hz; apply hx; linarith
  unfold betaCoord
  convert (hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)) h using 1
  dsimp
  field_simp
  <;> ring

theorem betaCoord_bij : Set.BijOn betaCoord (Ioi 0) (Ioo 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx' : 0 < x := hx
    exact ⟨div_pos hx' (by linarith),
      (div_lt_iff₀ (by linarith : 0 < 1+x)).2 (by linarith)⟩
  · intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    unfold betaCoord at hxy
    have := (div_eq_div_iff (by linarith : 1+x ≠ 0) (by linarith : 1+y ≠ 0)).mp hxy
    linarith
  · intro b hb
    have h : 0 < 1-b := by linarith [hb.2]
    refine ⟨b/(1-b), div_pos hb.1 h, ?_⟩
    have hp : 0 < b/(1-b) := div_pos hb.1 h
    unfold betaCoord
    field_simp
    <;> ring

theorem beta_weight_exact (n j : ℕ) (hj : j < n) (x : ℝ) (hx : 0 ≤ x) :
    betaKernel n j (betaCoord x) * ((1+x)⁻¹ ^ 2) =
      x^j * (1+x)⁻¹ ^ (n+1) := by
  have h : 1+x ≠ 0 := by linarith
  have h1 : 1 - betaCoord x = (1+x)⁻¹ := by
    unfold betaCoord
    field_simp
    <;> ring
  have hN : j + (n-j-1) + 2 = n+1 := by omega
  unfold betaKernel
  rw [h1]
  simp only [betaCoord, div_eq_mul_inv, mul_pow]
  rw [← hN, pow_add, pow_add]
  ring


theorem beta_pulls_back (n j : ℕ) (hj : j < n) (f : ℝ → ℝ) :
    (∫ b in Ioo 0 1, betaKernel n j b * f b) =
      ∫ x in Ioi 0, (x^j * (1+x)⁻¹ ^ (n+1)) * f (betaCoord x) := by
  have image : betaCoord '' Ioi 0 = Ioo 0 1 := betaCoord_bij.image_eq
  rw [← image, integral_image_eq_integral_abs_deriv_smul (f' := fun x => (1+x)⁻¹ ^ 2)
    measurableSet_Ioi (fun x hx => (betaCoord_hasDerivAt (by
      have hh : 0 < x := hx
      linarith)).hasDerivWithinAt) betaCoord_bij.injOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [abs_of_nonneg (sq_nonneg _), smul_eq_mul]
  have hh : 0 < x := hx
  rw [← beta_weight_exact n j hj x hh.le]
  ring

#print axioms beta_pulls_back
end SphericalCap
