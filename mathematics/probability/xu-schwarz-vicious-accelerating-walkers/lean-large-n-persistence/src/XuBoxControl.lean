import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
namespace XuLargeN

noncomputable def controlPosition (δ a b s : ℝ) : ℝ :=
  a * ((1 + 2*s) * (1-s)^2) + (b - 3*δ*a/2) * (s * (1-s)^2)

noncomputable def controlDerivative (δ a b s : ℝ) : ℝ :=
  a*(-6*s+6*s^2) + (b-3*δ*a/2)*(1-4*s+3*s^2)

noncomputable def controlVelocity (δ a b s : ℝ) : ℝ :=
  controlDerivative δ a b s + 3*δ/2 * controlPosition δ a b s

theorem controlPosition_hasDerivAt (δ a b s : ℝ) :
    HasDerivAt (controlPosition δ a b) (controlDerivative δ a b s) s := by
  unfold controlPosition controlDerivative
  convert (((hasDerivAt_const s 1).add ((hasDerivAt_id s).const_mul 2)).mul
    (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).pow 2)).const_mul a |>.add
    ((((hasDerivAt_id s).mul (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).pow 2))).const_mul
      (b - 3*δ*a/2)) using 1
  dsimp
  ring

theorem control_phase_jets (δ a b : ℝ) :
    controlPosition δ a b 0 = a ∧ controlVelocity δ a b 0 = b ∧
    controlPosition δ a b 1 = 0 ∧ controlVelocity δ a b 1 = 0 := by
  simp only [controlVelocity,controlDerivative,controlPosition]
  constructor <;> [ring; constructor]
  · ring
  · constructor <;> ring

theorem controlPosition_abs_le {δ a b s : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : |a| ≤ (1:ℝ)/32) (hb : |b| ≤ (1:ℝ)/32) :
    |controlPosition δ a b s| ≤ (7:ℝ)/64 := by
  have h0 : 0 ≤ (1+2*s)*(1-s)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h1 : (1+2*s)*(1-s)^2 ≤ 1 := by
    have h : 0 ≤ s^2 * (3-2*s) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have k0 : 0 ≤ s*(1-s)^2 := mul_nonneg hs0 (sq_nonneg _)
  have k1 : s*(1-s)^2 ≤ 1 := by
    have h : (1-s)^2 ≤ 1 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
    exact mul_le_of_le_one_left (sq_nonneg _) hs1 |>.trans h
  have hδ : |3*δ/2*a| ≤ (3:ℝ)/64 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3*δ/2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (abs_nonneg a)]
  have hab : |b - 3*δ*a/2| ≤ (5:ℝ)/64 := by
    have e : 3*δ*a/2 = 3*δ/2*a := by ring
    rw [e]
    linarith [abs_sub b (3*δ/2*a), hδ]
  unfold controlPosition
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg h0,abs_mul,abs_of_nonneg k0]
  have ha' := mul_le_of_le_one_right (abs_nonneg a) h1
  have hb' := mul_le_of_le_one_right (abs_nonneg (b-3*δ*a/2)) k1
  linarith
end XuLargeN
