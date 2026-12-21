import SteklovStripTrig
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
The exact transverse profiles in the true planar strip.  The horizontal
boundary data are normalized to (1, ±1), with no mass assigned to the
vertical Dirichlet cut.  This module derives the Green-identity factor
by an actual one-dimensional interval integration, not a spectral input.
-/
noncomputable section
open MeasureTheory Set
open scoped Interval

namespace SharpSteklov

def paritySign (odd : Bool) : ℝ := if odd then -1 else 1

theorem paritySign_not (odd : Bool) : paritySign (!odd) = -paritySign odd := by
  cases odd <;> norm_num [paritySign]

def rawTransverse (q : ℝ) (odd : Bool) (y : ℝ) : ℝ :=
  if odd then Real.sinh (q*y) else Real.cosh (q*y)

def stripVertical (q h : ℝ) (odd : Bool) (y : ℝ) : ℝ :=
  rawTransverse q odd y / rawTransverse q odd h

def stripVerticalDy (q h : ℝ) (odd : Bool) (y : ℝ) : ℝ :=
  q * rawTransverse q (!odd) y / rawTransverse q odd h

def stripBranch (q h : ℝ) (odd : Bool) : ℝ := stripVerticalDy q h odd h

theorem stripBranch_eq (q h : ℝ) (odd : Bool) :
    stripBranch q h odd =
      if odd then q*(Real.cosh (q*h)/Real.sinh (q*h)) else q*Real.tanh (q*h) := by
  cases odd <;> simp [stripBranch,stripVerticalDy,rawTransverse,mul_div_assoc,
    Real.tanh_eq_sinh_div_cosh]

theorem rawTransverse_continuous (q : ℝ) (odd : Bool) :
    Continuous (rawTransverse q odd) := by
  cases odd
  · exact Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  · exact Real.continuous_sinh.comp (continuous_const.mul continuous_id)

theorem stripVertical_continuous (q h : ℝ) (odd : Bool) :
    Continuous (stripVertical q h odd) :=
  (rawTransverse_continuous q odd).div_const _

theorem stripVertical_smooth (q h : ℝ) (odd : Bool) :
    ContDiff ℝ ⊤ (stripVertical q h odd) := by
  cases odd
  · exact (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).div_const _
  · exact (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _

theorem stripVerticalDy_continuous (q h : ℝ) (odd : Bool) :
    Continuous (stripVerticalDy q h odd) :=
  (continuous_const.mul (rawTransverse_continuous q (!odd))).div_const _

theorem rawTransverse_pos {q h : ℝ} (hq : 0 < q) (hh : 0 < h) (odd : Bool) :
    0 < rawTransverse q odd h := by
  cases odd
  · exact Real.cosh_pos _
  · exact Real.sinh_pos_iff.mpr (mul_pos hq hh)

theorem rawTransverse_neg (q : ℝ) (odd : Bool) (y : ℝ) :
    rawTransverse q odd (-y) = paritySign odd * rawTransverse q odd y := by
  cases odd <;> simp [rawTransverse,paritySign,mul_neg,Real.cosh_neg,Real.sinh_neg]

theorem stripVertical_top {q h : ℝ} (hq : 0 < q) (hh : 0 < h) (odd : Bool) :
    stripVertical q h odd h = 1 :=
  div_self (rawTransverse_pos hq hh odd).ne'

theorem stripVertical_bottom {q h : ℝ} (hq : 0 < q) (hh : 0 < h) (odd : Bool) :
    stripVertical q h odd (-h) = paritySign odd := by
  rw [stripVertical, rawTransverse_neg q odd h, mul_div_assoc,
    div_self (rawTransverse_pos hq hh odd).ne',mul_one]

theorem stripVerticalDy_bottom (q h : ℝ) (odd : Bool) :
    stripVerticalDy q h odd (-h) = -paritySign odd * stripBranch q h odd := by
  unfold stripBranch stripVerticalDy
  rw [rawTransverse_neg q (!odd) h, paritySign_not]
  simp only [div_eq_mul_inv]
  ring

private theorem hasDerivAt_rawTransverse (q : ℝ) (odd : Bool) (y : ℝ) :
    HasDerivAt (rawTransverse q odd) (q*rawTransverse q (!odd) y) y := by
  have hl : HasDerivAt (fun z : ℝ => q*z) q y := by
    simpa using (hasDerivAt_id y).const_mul q
  cases odd
  · simpa [rawTransverse,Function.comp_def,mul_comm] using
      ((Real.hasDerivAt_cosh (q*y)).comp y hl)
  · simpa [rawTransverse,Function.comp_def,mul_comm] using
      ((Real.hasDerivAt_sinh (q*y)).comp y hl)

theorem hasDerivAt_stripVertical (q h : ℝ) (odd : Bool) (y : ℝ) :
    HasDerivAt (stripVertical q h odd) (stripVerticalDy q h odd y) y :=
  (hasDerivAt_rawTransverse q odd y).div_const _

theorem hasDerivAt_stripVerticalDy (q h : ℝ) (odd : Bool) (y : ℝ) :
    HasDerivAt (stripVerticalDy q h odd) (q^2 * stripVertical q h odd y) y := by
  have d := ((hasDerivAt_rawTransverse q (!odd) y).const_mul q).div_const (rawTransverse q odd h)
  change HasDerivAt (fun z : ℝ => q*rawTransverse q (!odd) z / rawTransverse q odd h)
    (q^2 * stripVertical q h odd y) y
  simpa [stripVertical,pow_two,mul_assoc,mul_div_assoc] using d

theorem stripVertical_green {q h : ℝ} (hq : 0 < q) (hh : 0 < h) (odd evenOdd : Bool) :
    (∫ y in -h..h, q^2 * (stripVertical q h odd y*stripVertical q h evenOdd y) +
      stripVerticalDy q h odd y*stripVerticalDy q h evenOdd y) =
      stripBranch q h odd * (1+paritySign odd*paritySign evenOdd) := by
  have d (y : ℝ) :
      HasDerivAt (fun z : ℝ => stripVerticalDy q h odd z * stripVertical q h evenOdd z)
        (q^2 * (stripVertical q h odd y*stripVertical q h evenOdd y) +
          stripVerticalDy q h odd y*stripVerticalDy q h evenOdd y) y := by
    convert (hasDerivAt_stripVerticalDy q h odd y).mul
      (hasDerivAt_stripVertical q h evenOdd y) using 1
    ring
  have hc : Continuous (fun y : ℝ => q^2 * (stripVertical q h odd y*stripVertical q h evenOdd y) +
      stripVerticalDy q h odd y*stripVerticalDy q h evenOdd y) :=
    (continuous_const.mul ((stripVertical_continuous q h odd).mul
      (stripVertical_continuous q h evenOdd))).add
      ((stripVerticalDy_continuous q h odd).mul (stripVerticalDy_continuous q h evenOdd))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
    (hc.intervalIntegrable (-h) h),stripVertical_top hq hh evenOdd,
    stripVerticalDy_bottom,stripVertical_bottom hq hh evenOdd]
  change stripBranch q h odd * 1 -
    (-paritySign odd * stripBranch q h odd) * paritySign evenOdd = _
  ring

end SharpSteklov
