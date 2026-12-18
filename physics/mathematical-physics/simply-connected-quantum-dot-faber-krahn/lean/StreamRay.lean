import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace StreamRay

noncomputable def ray (r θ : ℝ) : ℂ :=
  (r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I)

theorem ray_norm {r θ : ℝ} (hr : 0 ≤ r) : ‖ray r θ‖ = r := by
  simp [ray,Real.norm_eq_abs, abs_of_nonneg hr,Complex.norm_exp]

theorem ray_power_im (r θ : ℝ) (k : ℕ) :
    (ray r θ ^ k).im = r^k * Real.sin ((k:ℝ)*θ) := by
  rw [ray,mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, Complex.exp_mul_I]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_mul, add_zero, zero_add]

theorem ray_pos {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hπ : θ < Real.pi) :
    0 < (ray r θ).im := by
  have h := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ hπ)
  have hh := ray_power_im r θ 1
  simp at hh
  rwa [hh]

theorem nonnegative_stream_obstruction (U : ℂ → ℝ) {A C R β : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hC : 0 ≤ C) (hR : 0 < R) (hβ : 0 < β)
    (hU : ∀ z : ℂ, 0 < z.im → ‖z‖ < R → 0 ≤ U z)
    (herr : ∀ z : ℂ, 0 < z.im → ‖z‖ < R →
      |U z - A*(z^(2*n+1)).im| ≤ C * ‖z‖^(((2*n+1:ℕ):ℝ)+β)) :
    A = 0 := by
  by_contra hA
  let k : ℕ := 2*n+1
  have hkr : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by dsimp [k]; omega)
  have hkp : (0:ℝ) < k := by linarith
  let δ := |A| / (C+1)
  have hδ : 0 < δ := div_pos (abs_pos.mpr hA) (by linarith)
  let ρ := δ ^ (1/β)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hδ _
  let r := min R ρ / 2
  have hr : 0 < r := div_pos (lt_min hR hρ) (by norm_num)
  have hrR : r < R := by
    dsimp [r]; linarith [min_le_left R ρ]
  have hrρ : r < ρ := by
    dsimp [r]; linarith [min_le_right R ρ]
  have hp : r^β < δ := by
    have h := Real.rpow_lt_rpow hr.le hrρ hβ
    have hh : ρ ^ β = δ := by
      rw [show ρ = δ ^ (1/β) from rfl, ← Real.rpow_mul hδ.le,
        show 1/β*β=1 by field_simp, Real.rpow_one]
    rwa [hh] at h
  have hsmall : C * r^β < |A| := by
    have h := (lt_div_iff₀ (by linarith : 0 < C+1)).mp hp
    linarith [Real.rpow_pos_of_pos hr β]
  let θ₁ := Real.pi / (2*(k:ℝ))
  let θ₂ := 3*Real.pi / (2*(k:ℝ))
  have hθ₁ : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hθ₂ : 0 < θ₂ := by dsimp [θ₂]; positivity
  have hθ₁π : θ₁ < Real.pi := by
    dsimp [θ₁]; apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_pos]
  have hθ₂π : θ₂ < Real.pi := by
    dsimp [θ₂]; apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_pos]
  have hmul₁ : (k:ℝ)*θ₁ = Real.pi / 2 := by dsimp [θ₁]; field_simp
  have hmul₂ : (k:ℝ)*θ₂ = 3*Real.pi / 2 := by dsimp [θ₂]; field_simp
  have hsin₂ : Real.sin (3*Real.pi/2) = -1 := by
    rw [show 3*Real.pi/2 = Real.pi/2 + Real.pi by ring, Real.sin_add_pi,Real.sin_pi_div_two]
  have hnorm (θ : ℝ) : ‖ray r θ‖ < R := by rw [ray_norm hr.le]; exact hrR
  have hcontr (θ : ℝ) (hi : 0 < (ray r θ).im)
      (hlead : A * (ray r θ ^ k).im = -(|A| *r^k)) : False := by
    have h := herr _ hi (hnorm θ)
    change |U (ray r θ) - A*(ray r θ ^ k).im| ≤ _ at h
    rw [hlead, ray_norm hr.le, Real.rpow_add hr, Real.rpow_natCast] at h
    have hu := hU _ hi (hnorm θ)
    have hm := mul_lt_mul_of_pos_right hsmall (pow_pos hr k)
    have ha := (le_abs_self (U (ray r θ) - -( |A| * r^k))).trans h
    nlinarith
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · apply hcontr θ₁ (ray_pos hr hθ₁ hθ₁π)
    rw [ray_power_im, hmul₁, Real.sin_pi_div_two, mul_one, abs_of_neg hneg]
    ring
  · apply hcontr θ₂ (ray_pos hr hθ₂ hθ₂π)
    rw [ray_power_im, hmul₂, hsin₂, abs_of_pos hpos]
    ring

end StreamRay
#print axioms StreamRay.ray_power_im
#print axioms StreamRay.nonnegative_stream_obstruction
