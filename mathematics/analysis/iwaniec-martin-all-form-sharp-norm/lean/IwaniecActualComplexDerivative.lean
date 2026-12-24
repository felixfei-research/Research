import IwaniecActualSpectralDerivativeLimit

/-! Literal Fourier coefficients of the actual Haar translations and
centered differences. The multiplier is i sin(ωt)/t with ω=2πk_j.
The spectral dominated convergence lemma therefore yields existence
of strong centered derivatives from any uniform difference bound. -/
set_option maxHeartbeats 2400000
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

def actualFourierMeasureRepr (ν : Measure (ActualTorus d)) (hν : ν=actualFourierHaar d) :
    H2 ν ℂ ≃ₗᵢ[ℂ] lp (fun _ : d→ℤ=>ℂ) 2 := by
  subst ν
  exact (mFourierBasis («d»:=d)).repr

theorem actualFourierMeasureRepr_integral (ν : Measure (ActualTorus d)) (hν : ν=actualFourierHaar d)
    (u : H2 ν ℂ) (k : d→ℤ) :
    actualFourierMeasureRepr ν hν u k=∫ q,mFourier (-k) q*u q ∂ν := by
  subst ν
  exact mFourierBasis_repr u k

def actualComplexFourierRepr : H2 μ ℂ ≃ₗᵢ[ℂ] lp (fun _ : d→ℤ=>ℂ) 2 :=
  actualFourierMeasureRepr μ actualTorusHaar_eq_FourierHaar

theorem actualComplexFourierRepr_integral (u : H2 μ ℂ) (k : d→ℤ) :
    actualComplexFourierRepr u k=∫ q,mFourier (-k) q*u q ∂μ :=
  actualFourierMeasureRepr_integral μ actualTorusHaar_eq_FourierHaar u k

theorem actualComplexFourierRepr_shift (u : H2 μ ℂ) (k : d→ℤ) (j : d) (t : ℝ) :
    actualComplexFourierRepr (actualTorusShift (actualCoordinateShift j t) u) k =
      Complex.exp (((actualModeFrequency k j*t:ℝ):ℂ)*Complex.I) * actualComplexFourierRepr u k := by
  rw [actualComplexFourierRepr_integral,actualComplexFourierRepr_integral]
  let y := actualCoordinateShift j t
  have hrep := actualTorusShift_rep y u
  have h1 : (∫ q,mFourier (-k) q*(actualTorusShift y u) q ∂μ) =
      ∫ q,mFourier (-k) q*u (q+y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hrep] with q hq
    rw [hq]
  rw [show actualCoordinateShift j t=y from rfl,h1,←integral_const_mul]
  let F (q : ActualTorus d) := Complex.exp (((actualModeFrequency k j*t:ℝ):ℂ)*Complex.I) *
      (mFourier (-k) q*u q)
  have hEq (q : ActualTorus d) :
      mFourier (-k) q*u (q+y)=F (actualTorusTranslation y q) := by
    unfold F
    change _=Complex.exp (((actualModeFrequency k j*t:ℝ):ℂ)*Complex.I)*
      (mFourier (-k) (q+y)*u (q+y))
    rw [show y=actualCoordinateShift j t from rfl,actualFourier_coordinate_shift]
    have hf : actualModeFrequency (-k) j= -actualModeFrequency k j := by
      simp [actualModeFrequency]
    rw [hf,neg_mul,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
    have he : Complex.exp (((actualModeFrequency k j*t:ℝ):ℂ)*Complex.I)≠0 :=
      Complex.exp_ne_zero _
    field_simp [he]
  calc
    _ = ∫ q,F (actualTorusTranslation y q) ∂μ := integral_congr_ae (Eventually.of_forall hEq)
    _ = ∫ q,F q ∂μ := (actualTorusTranslation_preserving y).integral_comp' F

theorem actualComplexFourierRepr_centered (u : H2 μ ℂ) (k : d→ℤ) (j : d) (t : ℝ) :
    actualComplexFourierRepr (actualCenteredDifference (actualCoordinateShift j t) t u) k =
      (Real.sin (actualModeFrequency k j*t)/t) •
        (Complex.I*actualComplexFourierRepr u k) := by
  rw [actualCenteredDifference_apply,←actualCoordinateShift_neg]
  change actualComplexFourierRepr ((↑((2*t)⁻¹):ℂ) •
      (actualTorusShift (actualCoordinateShift j t) u-actualTorusShift (actualCoordinateShift j (-t)) u)) k=_
  rw [map_smul,map_sub,lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,Pi.sub_apply,
    actualComplexFourierRepr_shift,actualComplexFourierRepr_shift,mul_neg,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
    ←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [smul_eq_mul,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  by_cases ht : t=0
  · simp [ht]
  · field_simp
    ring

theorem actual_complex_centered_derivative_exists (u : H2 μ ℂ) (j : d)
    (ts : ℕ→ℝ) (ht0 : Tendsto ts atTop (𝓝 0)) (htn : ∀ k,ts k≠0)
    (K : ℝ) (hBound : ∀ k,‖actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) u‖≤K) :
    ∃ Du : H2 μ ℂ,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) u)
      atTop (𝓝 Du) := by
  let F (k : ℕ) := actualComplexFourierRepr (actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) u)
  have hFB (k : ℕ) : ‖F k‖≤K := by
    unfold F
    rw [LinearIsometryEquiv.norm_map]
    exact hBound k
  obtain ⟨f,_,hf⟩ := actual_fourier_l2_bounded_difference_limit (fun k=>actualModeFrequency k j)
    (fun k=>Complex.I*actualComplexFourierRepr u k) ts ht0 htn F K
      (fun h k=>actualComplexFourierRepr_centered u k j (ts h)) hFB
  refine ⟨actualComplexFourierRepr.symm f,?_⟩
  have hh := ((actualComplexFourierRepr (n:=n)).symm.continuous.tendsto f).comp hf
  simpa [F,Function.comp_def] using hh

#print axioms IwaniecMartin.actualComplexFourierRepr_integral
#print axioms IwaniecMartin.actualComplexFourierRepr_shift
#print axioms IwaniecMartin.actualComplexFourierRepr_centered
#print axioms IwaniecMartin.actual_complex_centered_derivative_exists
end IwaniecMartin
