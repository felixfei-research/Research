import EHZNormalizedPlanarEllipsePolar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

noncomputable section
open Set

namespace EHZQuarterTurn

def angularDot (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * Real.cos t + p.2 * Real.sin t

/-- Actual Euclidean support function on unit directions, not a substitute
quadratic set or a formal chosen maximum. -/
def actualPlanarAngularSupport (K : Set (ℝ × ℝ)) (t : ℝ) : ℝ :=
  sSup (angularDot t '' K)

theorem angularSupport_isGreatest (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hne : K.Nonempty) (t : ℝ) :
    IsGreatest (angularDot t '' K) (actualPlanarAngularSupport K t) := by
  have hc : Continuous (angularDot t) :=
    (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  exact (hK.image hc).isGreatest_sSup (hne.image _)

private theorem real_pair_has_positive_polar_direction (x y : ℝ)
    (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ t r : ℝ, 0 < r ∧ x = r * Real.cos t ∧ y = r * Real.sin t := by
  let z : ℂ := ⟨x, y⟩
  have hz : z ≠ 0 := by
    intro he
    have hx := congrArg Complex.re he
    have hy := congrArg Complex.im he
    exact h.elim (fun hn => hn hx) (fun hn => hn hy)
  exact ⟨Complex.arg z, ‖z‖, norm_pos_iff.mpr hz,
    (Complex.norm_mul_cos_arg z).symm, (Complex.norm_mul_sin_arg z).symm⟩

private theorem planar_linear_form_coordinates (l : StrongDual ℝ (ℝ × ℝ)) (p : ℝ × ℝ) :
    l p = p.1 * l (1, 0) + p.2 * l (0, 1) := by
  have h : (p.1 : ℝ) • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) = p := by
    apply Prod.ext
    · change p.1 * 1 + p.2 * 0 = p.1
      ring
    · change p.1 * 0 + p.2 * 1 = p.2
      ring
  calc
    l p = l (p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ)) := congrArg l h.symm
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

/-- Separation supplies the literal body back from its actual support, using
unit directions only. Every direction is obtained by a positive rescaling. -/
theorem mem_planar_iff_angularSupport (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hKV : Convex ℝ K) (hne : K.Nonempty) (p : ℝ × ℝ) :
    p ∈ K ↔ ∀ t, angularDot t p ≤ actualPlanarAngularSupport K t := by
  constructor
  · intro hp t
    exact (angularSupport_isGreatest K hK hne t).2 ⟨p, hp, rfl⟩
  · intro hp
    by_contra hn
    obtain ⟨l, z, hlK, hzp⟩ := geometric_hahn_banach_closed_point hKV hK.isClosed hn
    have hnz : l (1, 0) ≠ 0 ∨ l (0, 1) ≠ 0 := by
      by_contra! h
      have hzq (q : ℝ × ℝ) : l q = 0 := by
        rw [planar_linear_form_coordinates, h.1, h.2, mul_zero, mul_zero, add_zero]
      obtain ⟨q, hq⟩ := hne
      have hl := hlK q hq
      rw [hzq q] at hl
      rw [hzq p] at hzp
      linarith
    obtain ⟨t, r, hr, he₁, he₂⟩ :=
      real_pair_has_positive_polar_direction (l (1, 0)) (l (0, 1)) hnz
    have hform (q : ℝ × ℝ) : l q = r * angularDot t q := by
      rw [planar_linear_form_coordinates, he₁, he₂, angularDot]
      ring
    obtain ⟨q, hq, hqt⟩ := (angularSupport_isGreatest K hK hne t).1
    have hle : l p ≤ l q := by
      rw [hform p, hform q, hqt]
      exact mul_le_mul_of_nonneg_left (hp t) hr.le
    exact (not_lt_of_ge hle) ((hlK q hq).trans hzp)

private theorem no_planar_harmonic_kernel (h : ℝ → ℝ) (hp : ∀ t, 0 < h t)
    (a b c d : ℝ)
    (hs : ∀ t, h t ^ 2 = (a * Real.cos t + b * Real.sin t) ^ 2 +
      (c * Real.cos t + d * Real.sin t) ^ 2)
    (x y : ℝ) (hx : a * x + b * y = 0) (hy : c * x + d * y = 0) :
    x = 0 ∧ y = 0 := by
  by_contra hn
  have hn' : x ≠ 0 ∨ y ≠ 0 := by
    by_cases hx' : x = 0
    · exact Or.inr (fun hy' => hn ⟨hx', hy'⟩)
    · exact Or.inl hx'
  obtain ⟨t, r, hr, h₁, h₂⟩ := real_pair_has_positive_polar_direction x y hn'
  have he (A B : ℝ) (hh : A * x + B * y = 0) :
      A * Real.cos t + B * Real.sin t = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hr.ne'
    calc
      (A * Real.cos t + B * Real.sin t) * r =
          A * (r * Real.cos t) + B * (r * Real.sin t) := by ring
      _ = 0 := by rwa [← h₁, ← h₂]
  have ht := hs t
  rw [he a b hx, he c d hy] at ht
  nlinarith only [ht, mul_pos (hp t) (hp t)]

/-- Exact positive quadratic coefficients for the original compact convex
body at which the angular proof gives both first harmonics. -/
theorem actual_planar_support_first_harmonics_is_positive_quadratic_ellipse
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKV : Convex ℝ K) (hne : K.Nonempty)
    (hp : ∀ t, 0 < actualPlanarAngularSupport K t) (a b c d : ℝ)
    (hs : ∀ t, actualPlanarAngularSupport K t ^ 2 =
      (a * Real.cos t + b * Real.sin t) ^ 2 + (c * Real.cos t + d * Real.sin t) ^ 2) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < A * C - B ^ 2 ∧
      K = {p | normalizedEllipseQ A B C p.1 p.2 ≤ 1} := by
  let Δ : ℝ := a * d - b * c
  have hΔ : Δ ≠ 0 := by
    intro he
    have hzero (x y : ℝ) (h₁ : a * x + b * y = 0) (h₂ : c * x + d * y = 0) :
        x = 0 ∧ y = 0 := no_planar_harmonic_kernel _ hp a b c d hs x y h₁ h₂
    have h₁ := hzero (-b) a (by ring) (by dsimp [Δ] at he; nlinarith only [he])
    have h₂ := hzero (-d) c (by dsimp [Δ] at he; nlinarith only [he]) (by ring)
    have h0 := hs 0
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, h₁.2, h₂.2] at h0
    nlinarith only [h0, mul_pos (hp 0) (hp 0)]
  let A : ℝ := (d ^ 2 + b ^ 2) / Δ ^ 2
  let B : ℝ := -(d * c + b * a) / Δ ^ 2
  let C : ℝ := (c ^ 2 + a ^ 2) / Δ ^ 2
  have hΔ2 : 0 < Δ ^ 2 := by
    simpa only [sq_abs] using pow_pos (abs_pos.mpr hΔ) 2
  have hA : 0 < A := by
    apply div_pos _ hΔ2
    by_contra! hbad
    have hd₂ : d ^ 2 = 0 :=
      le_antisymm (by linarith only [hbad, sq_nonneg b]) (sq_nonneg d)
    have hb₂ : b ^ 2 = 0 :=
      le_antisymm (by linarith only [hbad, sq_nonneg d]) (sq_nonneg b)
    have hd : d = 0 := pow_eq_zero hd₂
    have hb : b = 0 := pow_eq_zero hb₂
    exact hΔ (by simp [Δ, hd, hb])
  have hdet : A * C - B ^ 2 = 1 / Δ ^ 2 := by
    dsimp [A, B, C]
    field_simp [hΔ] <;> dsimp [Δ] <;> ring
  refine ⟨A, B, C, hA, ?_, ?_⟩
  · rw [hdet]
    exact div_pos zero_lt_one hΔ2
  ext p
  change p ∈ K ↔ normalizedEllipseQ A B C p.1 p.2 ≤ 1
  let u : ℝ := (d * p.1 - c * p.2) / Δ
  let v : ℝ := (a * p.2 - b * p.1) / Δ
  have hp₁ : p.1 = a * u + c * v := by
    dsimp [u, v]
    field_simp [hΔ] <;> dsimp [Δ] <;> ring
  have hp₂ : p.2 = b * u + d * v := by
    dsimp [u, v]
    field_simp [hΔ] <;> dsimp [Δ] <;> ring
  have hQ : normalizedEllipseQ A B C p.1 p.2 = u ^ 2 + v ^ 2 := by
    dsimp [A, B, C, u, v, normalizedEllipseQ]
    field_simp [hΔ] <;> ring
  have hdot (t : ℝ) : angularDot t p =
      u * (a * Real.cos t + b * Real.sin t) + v * (c * Real.cos t + d * Real.sin t) := by
    rw [angularDot, hp₁, hp₂]
    ring
  rw [hQ, mem_planar_iff_angularSupport K hK hKV hne]
  constructor
  · intro hKp
    let x : ℝ := (d * u - b * v) / Δ
    let y : ℝ := (a * v - c * u) / Δ
    have hx : a * x + b * y = u := by
      dsimp [x, y]
      field_simp [hΔ] <;> dsimp [Δ] <;> ring
    have hy : c * x + d * y = v := by
      dsimp [x, y]
      field_simp [hΔ] <;> dsimp [Δ] <;> ring
    by_cases hxy : x = 0 ∧ y = 0
    · have hu : u = 0 := by simpa only [hxy.1, hxy.2, mul_zero, add_zero] using hx.symm
      have hv : v = 0 := by simpa only [hxy.1, hxy.2, mul_zero, add_zero] using hy.symm
      norm_num [hu, hv]
    have hn : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! h
      exact hxy h
    obtain ⟨t, r, hr, h₁, h₂⟩ := real_pair_has_positive_polar_direction x y hn
    let s : ℝ := a * Real.cos t + b * Real.sin t
    let q : ℝ := c * Real.cos t + d * Real.sin t
    have hs₁ : s * r = u := by
      calc
        _ = a * (r * Real.cos t) + b * (r * Real.sin t) := by dsimp [s]; ring
        _ = _ := by simpa only [← h₁, ← h₂] using hx
    have hs₂ : q * r = v := by
      calc
        _ = c * (r * Real.cos t) + d * (r * Real.sin t) := by dsimp [q]; ring
        _ = _ := by simpa only [← h₁, ← h₂] using hy
    have hnum : angularDot t p * r = u ^ 2 + v ^ 2 := by
      calc
        _ = u * (s * r) + v * (q * r) := by rw [hdot t]; dsimp [s, q]; ring
        _ = _ := by rw [hs₁, hs₂] <;> ring
    have hrad : (actualPlanarAngularSupport K t * r) ^ 2 = u ^ 2 + v ^ 2 := by
      calc
        _ = (s ^ 2 + q ^ 2) * r ^ 2 := by rw [mul_pow, hs t]
        _ = (s * r) ^ 2 + (q * r) ^ 2 := by ring
        _ = _ := by rw [hs₁, hs₂]
    have hle := mul_le_mul_of_nonneg_right (hKp t) hr.le
    rw [hnum] at hle
    have hnq : 0 ≤ u ^ 2 + v ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsquare := pow_le_pow_left₀ hnq hle 2
    rw [hrad] at hsquare
    by_contra! hbig
    have hpositive : 0 < (u ^ 2 + v ^ 2) * (u ^ 2 + v ^ 2 - 1) :=
      mul_pos (zero_lt_one.trans hbig) (sub_pos.mpr hbig)
    nlinarith only [hsquare, hpositive]
  · intro hUv t
    let s : ℝ := a * Real.cos t + b * Real.sin t
    let q : ℝ := c * Real.cos t + d * Real.sin t
    have he : angularDot t p = u * s + v * q := hdot t
    have ht : actualPlanarAngularSupport K t ^ 2 = s ^ 2 + q ^ 2 := hs t
    have hcauchy : (u * s + v * q) ^ 2 ≤ (u ^ 2 + v ^ 2) * (s ^ 2 + q ^ 2) := by
      nlinarith only [sq_nonneg (u * q - v * s)]
    have hrad : (angularDot t p) ^ 2 ≤ actualPlanarAngularSupport K t ^ 2 := by
      rw [he, ht]
      exact hcauchy.trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hUv (add_nonneg (sq_nonneg s) (sq_nonneg q)))
    by_contra! hbad
    have hsum : 0 < angularDot t p + actualPlanarAngularSupport K t :=
      add_pos ((hp t).trans hbad) (hp t)
    have hdiff : 0 < angularDot t p - actualPlanarAngularSupport K t := sub_pos.mpr hbad
    nlinarith only [hrad, mul_pos hsum hdiff]

#print axioms actual_planar_support_first_harmonics_is_positive_quadratic_ellipse

end EHZQuarterTurn
