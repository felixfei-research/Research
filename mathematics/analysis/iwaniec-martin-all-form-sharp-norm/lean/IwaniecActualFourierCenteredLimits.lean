import IwaniecActualFourierExteriorKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Genuine translation differences of real and imaginary Fourier
tests converge strongly in Haar L² to their actual directional jets.
This is exact sine-over-step convergence, not a test-regularity premise. -/
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology Complex UnitAddTorus
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

def actualCoordinateShift (j : d) (t : ℝ) : ActualTorus d :=
  actualTorusFold (t • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))

theorem actualCoordinateShift_neg (j : d) (t : ℝ) :
    actualCoordinateShift j (-t)= -actualCoordinateShift j t := by
  have hh := actualTorusFold_add ((-t) • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))
    (t • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))
  rw [←add_smul,neg_add_cancel,zero_smul] at hh
  have hz : actualTorusFold (0:d→ℝ)=0 := by funext j; simp [actualTorusFold]
  rw [hz] at hh
  exact eq_neg_of_add_eq_zero_left hh.symm

theorem actualFourier_coordinate_shift (k : d→ℤ) (q : ActualTorus d) (j : d) (t : ℝ) :
    mFourier k (q+actualCoordinateShift j t)=mFourier k q *
      Complex.exp (((actualModeFrequency k j*t:ℝ):ℂ)*Complex.I) := by
  obtain ⟨x,rfl⟩ := actualTorusFold_surjective q
  rw [actualCoordinateShift,←actualTorusFold_add,actualFourier_fold_formula,
    actualFourier_fold_formula]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,mul_add,
    Finset.sum_add_distrib,Complex.exp_add]
  congr 1
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [actualFourierSlope,actualModeFrequency]; ring
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · simp

theorem actualFourier_real_centered_difference (k : d→ℤ) (v : U) (j : d) (t : ℝ) :
    actualCenteredDifference (actualCoordinateShift j t) t (actualWeakTestValue (actualFourierRealTest k v)) =
    (-(Real.sin (actualModeFrequency k j*t)/t)) • actualWeakTestValue (actualFourierImagTest k v) := by
  unfold actualWeakTestValue
  rw [actualCenteredDifference_apply,←actualCoordinateShift_neg,actualTorusShift_continuousL2,actualTorusShift_continuousL2,
    ←map_sub,←map_smul,←map_smul]
  congr 1
  ext q
  change (2*t)⁻¹ • ((mFourier k (q+actualCoordinateShift j t)).re • v-
    (mFourier k (q+actualCoordinateShift j (-t))).re • v)=
      (-(Real.sin (actualModeFrequency k j*t)/t)) • ((mFourier k q).im • v)
  rw [actualFourier_coordinate_shift,actualFourier_coordinate_shift,mul_neg,
    Complex.mul_re,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg,
    ←sub_smul,smul_smul,smul_smul]
  congr 1
  by_cases ht : t=0
  · simp [ht]
  · field_simp
    ring

theorem actualFourier_imag_centered_difference (k : d→ℤ) (v : U) (j : d) (t : ℝ) :
    actualCenteredDifference (actualCoordinateShift j t) t (actualWeakTestValue (actualFourierImagTest k v)) =
    (Real.sin (actualModeFrequency k j*t)/t) • actualWeakTestValue (actualFourierRealTest k v) := by
  unfold actualWeakTestValue
  rw [actualCenteredDifference_apply,←actualCoordinateShift_neg,actualTorusShift_continuousL2,actualTorusShift_continuousL2,
    ←map_sub,←map_smul,←map_smul]
  congr 1
  ext q
  change (2*t)⁻¹ • ((mFourier k (q+actualCoordinateShift j t)).im • v-
    (mFourier k (q+actualCoordinateShift j (-t))).im • v)=
      (Real.sin (actualModeFrequency k j*t)/t) • ((mFourier k q).re • v)
  rw [actualFourier_coordinate_shift,actualFourier_coordinate_shift,mul_neg,
    Complex.mul_im,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg,
    ←sub_smul,smul_smul,smul_smul]
  congr 1
  by_cases ht : t=0
  · simp [ht]
  · field_simp
    ring

theorem actual_sin_frequency_difference_limit (ω : ℝ) (ts : ℕ→ℝ)
    (h0 : Tendsto ts atTop (𝓝 0)) (hn : ∀ k,ts k≠0) :
    Tendsto (fun k=>Real.sin (ω*ts k)/ts k) atTop (𝓝 ω) := by
  have hh := (Real.hasDerivAt_sin (ω*0)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_mul ω)
  have h : HasDerivAt (fun t : ℝ=>Real.sin (ω*t)) ω 0 := by simpa using hh
  have hSlope := h.tendsto_slope_zero
  have hts : Tendsto ts atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨h0,Eventually.of_forall (fun k=>by simpa using hn k)⟩
  have h' := hSlope.comp hts
  simpa [Function.comp_def,div_eq_inv_mul,smul_eq_mul] using h'

theorem actualFourier_real_centered_limit (k : d→ℤ) (v : U) (j : d) (ts : ℕ→ℝ)
    (h0 : Tendsto ts atTop (𝓝 0)) (hn : ∀ k,ts k≠0) :
    Tendsto (fun l=>actualCenteredDifference (actualCoordinateShift j (ts l)) (ts l)
      (actualWeakTestValue (actualFourierRealTest k v))) atTop
        (𝓝 (torusContinuousL2 ((actualFourierRealTest k v).jet j))) := by
  have h := ((actual_sin_frequency_difference_limit (actualModeFrequency k j) ts h0 hn).neg).smul
    (tendsto_const_nhds (x:=actualWeakTestValue (actualFourierImagTest k v)))
  have he : torusContinuousL2 ((actualFourierRealTest k v).jet j)=
    (-actualModeFrequency k j) • actualWeakTestValue (actualFourierImagTest k v) := by
    unfold actualWeakTestValue
    rw [←map_smul]
    congr 1
    ext q
    rw [actualFourier_real_jet]
    change _=(-actualModeFrequency k j) • ((mFourier k q).im • v)
    rw [smul_smul]
  rw [he]
  simpa only [actualFourier_real_centered_difference] using h

theorem actualFourier_imag_centered_limit (k : d→ℤ) (v : U) (j : d) (ts : ℕ→ℝ)
    (h0 : Tendsto ts atTop (𝓝 0)) (hn : ∀ k,ts k≠0) :
    Tendsto (fun l=>actualCenteredDifference (actualCoordinateShift j (ts l)) (ts l)
      (actualWeakTestValue (actualFourierImagTest k v))) atTop
        (𝓝 (torusContinuousL2 ((actualFourierImagTest k v).jet j))) := by
  have h := (actual_sin_frequency_difference_limit (actualModeFrequency k j) ts h0 hn).smul
    (tendsto_const_nhds (x:=actualWeakTestValue (actualFourierRealTest k v)))
  have he : torusContinuousL2 ((actualFourierImagTest k v).jet j)=
    (actualModeFrequency k j) • actualWeakTestValue (actualFourierRealTest k v) := by
    unfold actualWeakTestValue
    rw [←map_smul]
    congr 1
    ext q
    rw [actualFourier_imag_jet]
    change _=(actualModeFrequency k j) • ((mFourier k q).re • v)
    rw [smul_smul]
  rw [he]
  simpa only [actualFourier_imag_centered_difference] using h

#print axioms IwaniecMartin.actualFourier_coordinate_shift
#print axioms IwaniecMartin.actualFourier_real_centered_difference
#print axioms IwaniecMartin.actualFourier_imag_centered_difference
#print axioms IwaniecMartin.actualFourier_real_centered_limit
#print axioms IwaniecMartin.actualFourier_imag_centered_limit
end IwaniecMartin
