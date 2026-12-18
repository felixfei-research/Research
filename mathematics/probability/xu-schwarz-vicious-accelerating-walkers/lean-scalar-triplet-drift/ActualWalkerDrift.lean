import ScalarHarmonic
import XuTriple

open Real Function
open scoped ContDiff
noncomputable section
namespace XuSchwarz

def pairHarmonic (H : ℝ → ℝ) (a v : ℝ) : ℝ :=
  a^(1/6:ℝ)*H (v/a^(1/3:ℝ))

def pairHarmonicTwo (H : ℝ → ℝ) (a v : ℝ) : ℝ :=
  pairHarmonic H (a/Real.sqrt 2) (v/Real.sqrt 2)

def actualPairSlope (H : ℝ → ℝ) (a v : ℝ) : ℝ :=
  pairHarmonic H a v / deriv (pairHarmonic H a) v

def actualPairSlopeTwo (H : ℝ → ℝ) (a v : ℝ) : ℝ :=
  pairHarmonicTwo H a v / deriv (pairHarmonicTwo H a) v

theorem pair_slope_formula {H : ℝ → ℝ} (hD : Differentiable ℝ H)
    (hHd : ∀ x, 0<deriv H x) {a : ℝ} (ha : 0<a) (v : ℝ) :
    actualPairSlope H a v = xuSlope (reciprocalSlope H) a v := by
  let R := a^(1/3:ℝ)
  let U := a^(1/6:ℝ)
  have hR : 0<R := rpow_pos_of_pos ha _
  have hU : 0<U := rpow_pos_of_pos ha _
  have hd := (((hD (v/R)).hasDerivAt).comp v ((hasDerivAt_id v).div_const R)).const_mul U
  unfold actualPairSlope xuSlope radialPerspective reciprocalSlope
  change U*H (v/R)/deriv (pairHarmonic H a) v = R*(H (v/R)/deriv H (v/R))
  have he : deriv (pairHarmonic H a) v = U*(deriv H (v/R)*(1/R)) := hd.deriv
  rw [he]
  field_simp [hR.ne',hU.ne',(hHd _).ne']

theorem pair_slope_two_formula {H : ℝ → ℝ} (hD : Differentiable ℝ H)
    (hHd : ∀ x, 0<deriv H x) {a : ℝ} (ha : 0<a) (v : ℝ) :
    actualPairSlopeTwo H a v = Real.sqrt 2 *
      xuSlope (reciprocalSlope H) (a/Real.sqrt 2) (v/Real.sqrt 2) := by
  let s := Real.sqrt 2
  have hp : 0<s := by unfold s; positivity
  let A := a/s
  let V := v/s
  have hA : 0<A := div_pos ha hp
  let R := A^(1/3:ℝ)
  let U := A^(1/6:ℝ)
  have hR : 0<R := rpow_pos_of_pos hA _
  have hU : 0<U := rpow_pos_of_pos hA _
  have hd := (((hD (V/R)).hasDerivAt).comp v
    (((hasDerivAt_id v).div_const s).div_const R)).const_mul U
  unfold actualPairSlopeTwo xuSlope radialPerspective reciprocalSlope
  change U*H (V/R)/deriv (pairHarmonicTwo H a) v = s*(R*(H (V/R)/deriv H (V/R)))
  have he : deriv (pairHarmonicTwo H a) v = U*(deriv H (V/R)*(1/s/R)) := hd.deriv
  rw [he]
  field_simp [hp.ne',hR.ne',hU.ne',(hHd _).ne']

/-- The actual logarithmic slope cross-drift, with the variance-two pair
normalization in the many-walker product. -/
theorem actual_xu_schwarz_strict_triple_drift {H : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ H) (hH : ∀ u, 0<H u) (hm : Monotone H)
    (ode : scalarODE H) (profile : TricomiProfile H)
    {N : ℕ} (hN : 3≤N) (x v : Fin N → ℝ) (hx : StrictMono x) :
    0 < signedTripleSum N x v (fun a u => (actualPairSlopeTwo H a u)⁻¹) := by
  have hD := hs.differentiable (by simp)
  have hHd := scalar_ode_Hprime_positive hs hH hm ode
  have hp : 0<Real.sqrt 2 := by positivity
  apply signedTripleSum_pos hN x v hx
  · intro a ha u
    rw [pair_slope_two_formula hD hHd ha]
    change 0 < (Real.sqrt 2 *
      ((a/Real.sqrt 2)^(1/3:ℝ) *
      (H ((u/Real.sqrt 2)/(a/Real.sqrt 2)^(1/3:ℝ)) /
        deriv H ((u/Real.sqrt 2)/(a/Real.sqrt 2)^(1/3:ℝ)))))⁻¹
    exact inv_pos.mpr (mul_pos hp (mul_pos (rpow_pos_of_pos (div_pos ha hp) _)
      (div_pos (hH _) (hHd _))))
  · intro a b ha hb u w
    simp only [inv_inv]
    rw [pair_slope_two_formula hD hHd ha,pair_slope_two_formula hD hHd hb,
      pair_slope_two_formula hD hHd (add_pos ha hb),add_div,add_div]
    have H := actual_xu_schwarz_slope_strict hs hH hm ode profile (div_pos ha hp) (div_pos hb hp)
      (u/Real.sqrt 2) (w/Real.sqrt 2)
    rw [← mul_add]
    exact mul_lt_mul_of_pos_left H hp

#print axioms actual_xu_schwarz_strict_triple_drift
end XuSchwarz
