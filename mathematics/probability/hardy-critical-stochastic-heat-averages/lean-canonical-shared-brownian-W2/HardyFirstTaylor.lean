import HardyPhysicalStop
namespace HardyShortTime

/-- Centered inverse-square Taylor remainder, in terms of the norm and
inner-product identity for a Euclidean displacement. -/
theorem inverse_sq_taylor {r v d s : ℝ}
    (hr : 0 < r) (hv : 0 ≤ v) (hvr : v ≤ r/2)
    (hd : |d| ≤ r*v) (hs : r/2 ≤ s)
    (hid : s^2 = r^2+2*d+v^2) :
    |1/s^2-1/r^2+2*d/r^4| ≤ 26*v^2/r^4 := by
  have hs0 : 0 < s := by linarith
  let q := 2*d+v^2
  have hq : |q| ≤ (5/2)*r*v := by
    calc
      _ ≤ |2*d|+|v^2| := abs_add_le _ _
      _ ≤ (5/2)*r*v := by
        rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), abs_of_nonneg (sq_nonneg v)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hvr) hv]
  have hq2 : q^2 ≤ ((5/2)*r*v)^2 := by
    simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg q) hq 2)
  have hrs : r^2 ≤ 4*s^2 := by
    have hmul := mul_nonneg (show 0 ≤ 2*s-r by linarith) (show 0 ≤ 2*s+r by positivity)
    nlinarith
  have hbound : q^2 ≤ 25*s^2*v^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (sq_nonneg v)]
  have heq : 1/s^2-1/r^2+2*d/r^4 = q^2/(r^4*s^2)-v^2/r^4 := by
    have hh : s^2 = r^2+q := by dsimp [q]; linarith
    have hnz : r^2+q ≠ 0 := by rw [← hh]; positivity
    rw [hh]
    field_simp
    dsimp [q]
    ring
  rw [heq]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ q^2/(r^4*s^2)),
    abs_of_nonneg (by positivity : 0 ≤ v^2/r^4)]
  have hh : q^2/(r^4*s^2) ≤ 25*v^2/r^4 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hb := mul_le_mul_of_nonneg_right hbound (show 0 ≤ r^4 by positivity)
    linear_combination hb
  calc
    _ ≤ 25*v^2/r^4 + v^2/r^4 := add_le_add_right hh _
    _ = _ := by ring
end HardyShortTime
