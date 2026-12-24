import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
The deterministic planar equality step in the EHZ proof. The input is
a centered ellipse in actual symplectic coordinates, with determinant
one. The output is equality with its one-sided symplectic polar. This
does not assume a polarity theorem or assert the planar area inequality.
-/

noncomputable section

namespace EHZQuarterTurn

/-- Quadratic form of a centered ellipse in the submitted plane coordinates. -/
def normalizedEllipseQ (a b c x y : ℝ) : ℝ := a * x ^ 2 + 2 * b * x * y + c * y ^ 2

private theorem normalizedEllipseQ_nonneg (a b c : ℝ) (ha : 0 < a)
    (hdet : a * c - b ^ 2 = 1) (x y : ℝ) : 0 ≤ normalizedEllipseQ a b c x y := by
  have hId : a * normalizedEllipseQ a b c x y =
      (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by
    unfold normalizedEllipseQ
    ring
  rw [hdet, one_mul] at hId
  by_contra hn
  have hneg := mul_neg_of_pos_of_neg ha (lt_of_not_ge hn)
  rw [hId] at hneg
  exact (not_lt_of_ge (add_nonneg (sq_nonneg _) (sq_nonneg _))) hneg

private theorem normalizedEllipseQ_pair_bound (a b c : ℝ) (ha : 0 < a)
    (hdet : a * c - b ^ 2 = 1) (u v x y : ℝ)
    (hu : normalizedEllipseQ a b c u v ≤ 1)
    (hx : normalizedEllipseQ a b c x y ≤ 1) :
    x * v - y * u ≤ 1 := by
  let l := a * x * u + b * (x * v + y * u) + c * y * v
  have hId : normalizedEllipseQ a b c x y * normalizedEllipseQ a b c u v - l ^ 2 =
      (a * c - b ^ 2) * (x * v - y * u) ^ 2 := by
    unfold normalizedEllipseQ l
    ring
  rw [hdet, one_mul] at hId
  have hp : normalizedEllipseQ a b c x y * normalizedEllipseQ a b c u v ≤ 1 := by
    calc
      _ ≤ 1 * normalizedEllipseQ a b c u v :=
        mul_le_mul_of_nonneg_right hx (normalizedEllipseQ_nonneg a b c ha hdet u v)
      _ = normalizedEllipseQ a b c u v := one_mul _
      _ ≤ 1 := hu
  have hSq : (x * v - y * u) ^ 2 ≤ 1 :=
    calc
      _ = normalizedEllipseQ a b c x y * normalizedEllipseQ a b c u v - l ^ 2 := hId.symm
      _ ≤ normalizedEllipseQ a b c x y * normalizedEllipseQ a b c u v :=
        sub_le_self _ (sq_nonneg l)
      _ ≤ 1 := hp
  by_contra h
  have hgt : 1 < x * v - y * u := lt_of_not_ge h
  have hPos : 0 < (x * v - y * u - 1) * (x * v - y * u + 1) :=
    mul_pos (sub_pos.mpr hgt) (by linarith only [hgt])
  nlinarith only [hSq, hPos]

/-- With symplectic pairing `ω((x,y),(u,v)) = x*v-y*u`, a centered
positive definite determinant-one quadratic ellipse is its exact polar. -/
theorem normalized_planar_ellipse_is_symplectic_self_polar (a b c : ℝ)
    (ha : 0 < a) (hdet : a * c - b ^ 2 = 1) (u v : ℝ) :
    (∀ x y : ℝ, normalizedEllipseQ a b c x y ≤ 1 → x * v - y * u ≤ 1) ↔
      normalizedEllipseQ a b c u v ≤ 1 := by
  constructor
  · intro hPolar
    by_contra hBad
    let d := normalizedEllipseQ a b c u v
    have hgt : 1 < d := lt_of_not_ge hBad
    have hpos : 0 < d := zero_lt_one.trans hgt
    let s := Real.sqrt d
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    have hs₂ : s ^ 2 = d := Real.sq_sqrt hpos.le
    have hsGt : 1 < s := by
      by_contra hn
      have hh : s ≤ 1 := le_of_not_gt hn
      have hSq : s ^ 2 ≤ 1 := by
        calc
          _ = s * s := pow_two s
          _ ≤ 1 * 1 := mul_le_mul hh hh hs.le zero_le_one
          _ = 1 := one_mul 1
      linarith only [hs₂, hSq, hgt]
    let x := b * u + c * v
    let y := -(a * u + b * v)
    have hx₀ : normalizedEllipseQ a b c x y = d := by
      have hId : normalizedEllipseQ a b c x y = (a * c - b ^ 2) * d := by
        unfold x y d normalizedEllipseQ
        ring
      rw [hdet, one_mul] at hId
      exact hId
    have hPair₀ : x * v - y * u = d := by
      unfold x y d normalizedEllipseQ
      ring
    have hUnit : normalizedEllipseQ a b c (x / s) (y / s) = 1 := by
      calc
        _ = normalizedEllipseQ a b c x y / s ^ 2 := by
          unfold normalizedEllipseQ
          field_simp [hs.ne'] <;> ring
        _ = d / s ^ 2 := by rw [hx₀]
        _ = 1 := by rw [hs₂, div_self hpos.ne']
    have hPair : (x / s) * v - (y / s) * u = s := by
      calc
        _ = (x * v - y * u) / s := by simp only [div_eq_mul_inv]; ring
        _ = d / s := by rw [hPair₀]
        _ = s := by rw [← hs₂]; field_simp [hs.ne'] <;> ring
    have hBound := hPolar (x / s) (y / s) hUnit.le
    rw [hPair] at hBound
    exact (not_le_of_gt hsGt) hBound
  · intro hu x y hx
    exact normalizedEllipseQ_pair_bound a b c ha hdet u v x y hu hx

end EHZQuarterTurn

#print axioms EHZQuarterTurn.normalized_planar_ellipse_is_symplectic_self_polar
