import CriticalRange.HLYActualTriangleFourier
import CriticalRange.HLYSoftGaussianFrequencyRectangle
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite correlated Gaussian soft box. The product Lebesgue measure
below is on dummy frequencies only, never on the Gaussian coordinates. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace CriticalRange

variable {ι : Type*} [Fintype ι]

def hlySoftFiniteLebesgue (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => (volume : Measure ℝ))

def hlySoftFiniteDot (u x : ι → ℝ) : ℝ := ∑ i, u i * x i

def hlySoftFinitePhase (u x : ι → ℝ) : ℂ :=
  Complex.exp ((hlySoftFiniteDot u x : ℂ) * Complex.I)

def hlySoftFiniteWeight (w u : ι → ℝ) : ℝ :=
  ∏ i, hlyTriangleAngularDensity (w i) (u i)

def hlySoftFiniteTent (w x : ι → ℝ) : ℝ :=
  ∏ i, hlyTriangleTent (w i) (x i)

def hlySoftFinitePhysicalBox (w : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, |x i| ≤ w i}

def hlySoftFiniteLower (σ w : ι → ℝ) : ℝ :=
  Real.exp (-(Fintype.card ι : ℝ) / 6) * ∏ i, w i / (4 * Real.pi * σ i)

private theorem hly_soft_finite_angular_density_continuous (w : ℝ) :
    Continuous (hlyTriangleAngularDensity w) := by
  have hlin : Continuous (fun u : ℝ => w * u / 2) :=
    (continuous_const.mul continuous_id).div_const 2
  unfold hlyTriangleAngularDensity hlyTriangleAngularSpectrum
  exact continuous_const.mul (continuous_const.mul
    ((Real.continuous_sinc.comp hlin).pow 2))

private theorem hly_soft_finite_weight_continuous (w : ι → ℝ) :
    Continuous (hlySoftFiniteWeight w) := by
  unfold hlySoftFiniteWeight
  exact continuous_finset_prod _ fun i _ =>
    (hly_soft_finite_angular_density_continuous (w i)).comp (continuous_apply i)

private theorem hly_soft_finite_weight_nonneg (w u : ι → ℝ) (hw : ∀ i, 0 < w i) :
    0 ≤ hlySoftFiniteWeight w u :=
  Finset.prod_nonneg fun i _ => hly_triangle_angular_density_nonneg (hw i) (u i)

private theorem hly_soft_finite_weight_integrable (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    Integrable (hlySoftFiniteWeight w) (hlySoftFiniteLebesgue ι) :=
  Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
    (fun i => (hly_triangle_angular_density_integral (hw i)).1)

private theorem hly_soft_finite_phase_norm (u x : ι → ℝ) :
    ‖hlySoftFinitePhase u x‖ = 1 := by
  simp [hlySoftFinitePhase, Complex.norm_exp, Complex.mul_I_re]

private theorem hly_soft_finite_phase_continuous :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) => hlySoftFinitePhase p.2 p.1) := by
  have hd : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => hlySoftFiniteDot p.2 p.1) := by
    unfold hlySoftFiniteDot
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).mul ((continuous_apply i).comp continuous_fst)
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp hd).mul continuous_const)

private theorem hly_soft_finite_quadratic_continuous (Q : ι → ι → ℝ) :
    Continuous (hlySoftGaussianQuadratic Q) := by
  unfold hlySoftGaussianQuadratic
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  exact continuous_const.mul ((continuous_apply i).mul (continuous_apply j))

/-- Finite product inversion as one integral against actual product Lebesgue. -/
theorem hly_soft_finite_product_inversion (w x : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (∫ u : ι → ℝ, hlySoftFinitePhase u x * (hlySoftFiniteWeight w u : ℂ)
      ∂(hlySoftFiniteLebesgue ι)) = (hlySoftFiniteTent w x : ℂ) := by
  let f : ι → ℝ → ℂ := fun i t =>
    Complex.exp (((t * x i : ℝ) : ℂ) * Complex.I) * (hlyTriangleAngularDensity (w i) t : ℂ)
  have he (u : ι → ℝ) : hlySoftFinitePhase u x * (hlySoftFiniteWeight w u : ℂ) =
      ∏ i, f i (u i) := by
    simp only [hlySoftFinitePhase, hlySoftFiniteDot, hlySoftFiniteWeight, f, Complex.ofReal_sum,
      Finset.sum_mul, Complex.exp_sum, Complex.ofReal_prod, Finset.prod_mul_distrib]
  calc
    _ = ∫ u : ι → ℝ, (∏ i, f i (u i)) ∂(hlySoftFiniteLebesgue ι) :=
      integral_congr_ae (ae_of_all _ he)
    _ = ∏ i, ∫ t : ℝ, f i t :=
      integral_fintype_prod_eq_prod (μ := fun _ : ι => (volume : Measure ℝ)) f
    _ = ∏ i, (hlyTriangleTent (w i) (x i) : ℂ) := by
      exact Finset.prod_congr rfl fun i _ => hly_triangle_tent_inverse_density (hw i) (x i)
    _ = _ := by simp only [hlySoftFiniteTent, Complex.ofReal_prod]

/-- The only probabilistic input here is the actual angular characteristic integral.
No factorization of the law is assumed or used. -/
theorem hly_soft_finite_expectation_fourier_of_characteristic
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (Q : ι → ι → ℝ)
    (hchar : ∀ u, (∫ x : ι → ℝ, hlySoftFinitePhase u x ∂P) =
      (Real.exp (-(hlySoftGaussianQuadratic Q u) / 2) : ℂ)) :
    (∫ x : ι → ℝ, hlySoftFiniteTent w x ∂P) =
      ∫ u : ι → ℝ, Real.exp (-(hlySoftGaussianQuadratic Q u) / 2) * hlySoftFiniteWeight w u
        ∂(hlySoftFiniteLebesgue ι) := by
  let ν := hlySoftFiniteLebesgue ι
  letI : SigmaFinite ν := by
    change SigmaFinite (Measure.pi (fun _ : ι => (volume : Measure ℝ)))
    infer_instance
  let k : (ι → ℝ) → (ι → ℝ) → ℂ := fun x u =>
    hlySoftFinitePhase u x * (hlySoftFiniteWeight w u : ℂ)
  have hc : Continuous (Function.uncurry k) :=
    hly_soft_finite_phase_continuous.mul
      (Complex.continuous_ofReal.comp ((hly_soft_finite_weight_continuous w).comp continuous_snd))
  have hdom : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      (1 : ℝ) * hlySoftFiniteWeight w p.2) (P.prod ν) :=
    (integrable_const (μ := P) (1 : ℝ)).mul_prod (hly_soft_finite_weight_integrable w hw)
  have hk : Integrable (Function.uncurry k) (P.prod ν) := by
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖hlySoftFinitePhase p.2 p.1 * (hlySoftFiniteWeight w p.2 : ℂ)‖ ≤
      (1 : ℝ) * hlySoftFiniteWeight w p.2
    rw [Complex.norm_mul, hly_soft_finite_phase_norm,
      Complex.norm_of_nonneg (hly_soft_finite_weight_nonneg w p.2 hw)]
  have hK (u : ι → ℝ) : (∫ x : ι → ℝ, k x u ∂P) =
      ((Real.exp (-(hlySoftGaussianQuadratic Q u) / 2) * hlySoftFiniteWeight w u : ℝ) : ℂ) := by
    dsimp only [k]
    rw [integral_mul_const, hchar u, Complex.ofReal_mul]
  apply Complex.ofReal_injective
  simp only [← integral_complex_ofReal]
  calc
    _ = ∫ x : ι → ℝ, (∫ u : ι → ℝ, k x u ∂ν) ∂P := by
      exact integral_congr_ae
        (ae_of_all _ fun x => (hly_soft_finite_product_inversion w x hw).symm)
    _ = ∫ u : ι → ℝ, (∫ x : ι → ℝ, k x u ∂P) ∂ν := integral_integral_swap hk
    _ = _ := integral_congr_ae (ae_of_all _ hK)

/-- Lower bound through nonnegative frequency restriction and the literal rectangle Jensen. -/
theorem hly_soft_finite_expectation_lower_of_characteristic
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (σ w : ι → ℝ) (hw : ∀ i, 0 < w i) (hwσ : ∀ i, w i ≤ σ i) (Q : ι → ι → ℝ)
    (hdiag : ∀ i, Q i i = (σ i) ^ 2) (hpsd : ∀ u, 0 ≤ hlySoftGaussianQuadratic Q u)
    (hchar : ∀ u, (∫ x : ι → ℝ, hlySoftFinitePhase u x ∂P) =
      (Real.exp (-(hlySoftGaussianQuadratic Q u) / 2) : ℂ)) :
    hlySoftFiniteLower σ w ≤ ∫ x : ι → ℝ, hlySoftFiniteTent w x ∂P := by
  rw [hly_soft_finite_expectation_fourier_of_characteristic P w hw Q hchar]
  have hσ (i : ι) : 0 < σ i := (hw i).trans_le (hwσ i)
  let ν := hlySoftFiniteLebesgue ι
  let R := hlySoftFrequencyRectangle σ
  let F : (ι → ℝ) → ℝ := fun u => Real.exp (-(hlySoftGaussianQuadratic Q u) / 2)
  let W : (ι → ℝ) → ℝ := hlySoftFiniteWeight w
  let C : ℝ := ∏ i, w i / (8 * Real.pi)
  let c : ℝ := ∏ i, σ i / 2
  have hCm (i : ι) : 0 ≤ w i / (8 * Real.pi) := div_nonneg (hw i).le (by positivity)
  have hC : 0 ≤ C := Finset.prod_nonneg fun i _ => hCm i
  have hF (u : ι → ℝ) : 0 ≤ F u := (Real.exp_pos _).le
  have hF₁ (u : ι → ℝ) : F u ≤ 1 := by
    change Real.exp (-(hlySoftGaussianQuadratic Q u) / 2) ≤ 1
    rw [← Real.exp_zero]
    exact Real.exp_monotone (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpsd u)) (by norm_num))
  have hFc : Continuous F :=
    Real.continuous_exp.comp ((hly_soft_finite_quadratic_continuous Q).neg.div_const 2)
  have hW (u : ι → ℝ) : 0 ≤ W u := hly_soft_finite_weight_nonneg w u hw
  have hIW : Integrable (fun u => F u * W u) ν := by
    refine (hly_soft_finite_weight_integrable w hw).mono'
      (hFc.mul (hly_soft_finite_weight_continuous w)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hF u) (hW u))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hF₁ u) (hW u)
  have hRM : MeasurableSet R :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hRfin : ν R ≠ ∞ := by
    change Measure.pi (fun _ : ι => (volume : Measure ℝ))
      (univ.pi (fun i => hlySoftFrequencyInterval (σ i))) ≠ ∞
    rw [Measure.pi_pi]
    apply ne_of_lt
    exact ENNReal.prod_lt_top fun i _ => by
      rw [hlySoftFrequencyInterval, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure (ν.restrict R) := isFiniteMeasure_restrict.mpr hRfin
  have hFI : Integrable F (ν.restrict R) :=
    (integrable_const (1 : ℝ)).mono' hFc.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (hF u)]; exact hF₁ u)
  have hbound (u : ι → ℝ) (hu : u ∈ R) : C ≤ W u := by
    change (∏ i, w i / (8 * Real.pi)) ≤ ∏ i, hlyTriangleAngularDensity (w i) (u i)
    apply Finset.prod_le_prod (fun i _ => hCm i)
    intro i _
    have hSet : u ∈ univ.pi (fun i => hlySoftFrequencyInterval (σ i)) := hu
    have hui : u i ∈ hlySoftFrequencyInterval (σ i) :=
      (Set.mem_pi.mp hSet) i (Set.mem_univ i)
    have ha : -((σ i)⁻¹) < u i ∧ u i ≤ (σ i)⁻¹ := hui
    exact hly_triangle_angular_density_lower (hw i) (hσ i) (hwσ i) (abs_le.mpr ⟨ha.1.le, ha.2⟩)
  have hj : Real.exp (-(Fintype.card ι : ℝ) / 6) / c ≤ ∫ u in R, F u ∂ν :=
    hly_soft_gaussian_frequency_rectangle_jensen σ Q hσ hdiag hpsd
  have hcRatio : C / c = ∏ i, w i / (4 * Real.pi * σ i) := by
    dsimp only [C, c]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp [Real.pi_ne_zero, (hσ i).ne'] <;> ring
  change hlySoftFiniteLower σ w ≤ ∫ u : ι → ℝ, F u * W u ∂ν
  calc
    _ = C * (Real.exp (-(Fintype.card ι : ℝ) / 6) / c) := by
      rw [hlySoftFiniteLower, ← hcRatio]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ C * (∫ u in R, F u ∂ν) := mul_le_mul_of_nonneg_left hj hC
    _ = ∫ u in R, C * F u ∂ν := (integral_const_mul C F).symm
    _ ≤ ∫ u in R, F u * W u ∂ν := by
      apply integral_mono_ae (hFI.const_mul C) hIW.integrableOn
      exact (ae_restrict_mem hRM).mono fun u hu => by
        change C * F u ≤ F u * W u
        rw [mul_comm C (F u)]
        exact mul_le_mul_of_nonneg_left (hbound u hu) (hF u)
    _ ≤ ∫ u : ι → ℝ, F u * W u ∂ν :=
      setIntegral_le_integral hIW (ae_of_all _ fun u => mul_nonneg (hF u) (hW u))

/-! Actual finite Gaussian law adapter. The covariance is not supplied as a
black box: the weighted variance is computed from the law's own coordinates. -/

def hlySoftFiniteCovariance (P : Measure (ι → ℝ)) (i j : ι) : ℝ :=
  covariance (fun x => x i) (fun x => x j) P

private def hlySoftFiniteCoord (i : ι) : (ι → ℝ) →L[ℝ] ℝ where
  toFun := fun x => x i
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  cont := continuous_apply i

private def hlySoftFiniteDotCLM (u : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ where
  toFun := hlySoftFiniteDot u
  map_add' := by
    intro x y
    simp only [hlySoftFiniteDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    change hlySoftFiniteDot u (c • x) = c * hlySoftFiniteDot u x
    simp only [hlySoftFiniteDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  cont := continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem hly_soft_finite_gaussian_variance (P : Measure (ι → ℝ)) [IsGaussian P] (u : ι → ℝ) :
    variance (hlySoftFiniteDot u) P = hlySoftGaussianQuadratic (hlySoftFiniteCovariance P) u := by
  have hi (i : ι) : MemLp (fun x : ι → ℝ => x i) 2 P :=
    IsGaussian.memLp_dual P (hlySoftFiniteCoord i) 2 (by simp)
  unfold hlySoftFiniteDot hlySoftGaussianQuadratic hlySoftFiniteCovariance
  rw [variance_fun_sum (X := fun i (x : ι → ℝ) => u i * x i)
    (fun i => (hi i).const_mul (u i))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_mul_left, covariance_mul_right]
  ring

theorem hly_soft_finite_gaussian_characteristic (P : Measure (ι → ℝ)) [IsGaussian P]
    (hmean : ∀ i, (∫ x : ι → ℝ, x i ∂P) = 0) (u : ι → ℝ) :
    (∫ x : ι → ℝ, hlySoftFinitePhase u x ∂P) =
      (Real.exp (-(hlySoftGaussianQuadratic (hlySoftFiniteCovariance P) u) / 2) : ℂ) := by
  let L : (ι → ℝ) →L[ℝ] ℝ := hlySoftFiniteDotCLM u
  have hi (i : ι) : Integrable (fun x : ι → ℝ => x i) P :=
    IsGaussian.integrable_dual P (hlySoftFiniteCoord i)
  have hm : (∫ x : ι → ℝ, L x ∂P) = 0 := by
    change (∫ x : ι → ℝ, ∑ i, u i * x i ∂P) = 0
    rw [integral_finset_sum _ (fun i _ => (hi i).const_mul (u i))]
    simp [integral_const_mul, hmean]
  have hv : variance L P = hlySoftGaussianQuadratic (hlySoftFiniteCovariance P) u :=
    hly_soft_finite_gaussian_variance P u
  change (∫ x : ι → ℝ, Complex.exp ((L x : ℂ) * Complex.I) ∂P) = _
  rw [← charFunDual_apply L]
  calc
    _ = Complex.exp (((∫ x : ι → ℝ, L x ∂P) : ℂ) * Complex.I - (variance L P : ℂ) / 2) := by
      simpa only [integral_complex_ofReal] using (IsGaussian.charFunDual_eq (μ := P) L)
    _ = _ := by
      simp only [integral_complex_ofReal, hm, hv, Complex.ofReal_zero, zero_mul, zero_sub,
        Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_div]

/-- Genuine joint Gaussian law on the actual finite coordinate space, with
centered coordinates and positive widths below their standard deviations.
No assertion of independent Gaussian coordinates or invertible covariance. -/
theorem hly_soft_finite_centered_gaussian_expected_tent_lower
    (P : Measure (ι → ℝ)) [IsGaussian P]
    (hmean : ∀ i, (∫ x : ι → ℝ, x i ∂P) = 0)
    (σ w : ι → ℝ) (hw : ∀ i, 0 < w i) (hwσ : ∀ i, w i ≤ σ i)
    (hvar : ∀ i, variance (fun x : ι → ℝ => x i) P = (σ i) ^ 2) :
    hlySoftFiniteLower σ w ≤ ∫ x : ι → ℝ, hlySoftFiniteTent w x ∂P := by
  have hdiag (i : ι) : hlySoftFiniteCovariance P i i = (σ i) ^ 2 := by
    unfold hlySoftFiniteCovariance
    rw [covariance_self (continuous_apply i).measurable.aemeasurable, hvar i]
  have hpsd (u : ι → ℝ) : 0 ≤ hlySoftGaussianQuadratic (hlySoftFiniteCovariance P) u := by
    rw [← hly_soft_finite_gaussian_variance P u]
    exact variance_nonneg (hlySoftFiniteDot u) P
  exact hly_soft_finite_expectation_lower_of_characteristic P σ w hw hwσ
    (hlySoftFiniteCovariance P) hdiag hpsd (hly_soft_finite_gaussian_characteristic P hmean)

/-- The tent expectation is bounded above by the literal closed physical-box mass. -/
theorem hly_soft_finite_expectation_le_physical_box
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (∫ x : ι → ℝ, hlySoftFiniteTent w x ∂P) ≤ P.real (hlySoftFinitePhysicalBox w) := by
  classical
  have hM : MeasurableSet (hlySoftFinitePhysicalBox w) := by
    have hb : hlySoftFinitePhysicalBox w = univ.pi (fun i => Set.Icc (-(w i)) (w i)) := by
      ext x
      change (∀ i, |x i| ≤ w i) ↔ x ∈ univ.pi (fun i => Set.Icc (-(w i)) (w i))
      constructor
      · intro hx
        exact Set.mem_pi.mpr fun i _ => Set.mem_Icc.mpr (abs_le.mp (hx i))
      · intro hx i
        exact abs_le.mpr (Set.mem_Icc.mp ((Set.mem_pi.mp hx) i (Set.mem_univ i)))
    rw [hb]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hC : Continuous (hlySoftFiniteTent w) := by
    unfold hlySoftFiniteTent
    refine continuous_finset_prod _ fun i _ => ?_
    change Continuous (fun x : ι → ℝ => max (w i - |x i|) 0 / w i)
    have hc : Continuous (fun x : ℝ => w i - |x|) := continuous_const.sub continuous_abs
    exact ((hc.max continuous_const).div_const (w i)).comp (continuous_apply i)
  have hTnonneg (x : ι → ℝ) : 0 ≤ hlySoftFiniteTent w x :=
    Finset.prod_nonneg fun i _ => hly_triangle_tent_nonneg (hw i) (x i)
  have hTone (x : ι → ℝ) : hlySoftFiniteTent w x ≤ 1 :=
    Finset.prod_le_one (fun i _ => hly_triangle_tent_nonneg (hw i) (x i))
      (fun i _ => hly_triangle_tent_le_one (hw i) (x i))
  have hI : Integrable (hlySoftFiniteTent w) P :=
    (integrable_const (1 : ℝ)).mono' hC.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hTnonneg x)]; exact hTone x)
  calc
    _ ≤ ∫ x : ι → ℝ, (hlySoftFinitePhysicalBox w).indicator (fun _ => (1 : ℝ)) x ∂P := by
      apply integral_mono hI ((integrable_const (1 : ℝ)).indicator hM)
      intro x
      by_cases hx : x ∈ hlySoftFinitePhysicalBox w
      · rw [Set.indicator_of_mem hx]
        exact hTone x
      · rw [Set.indicator_of_notMem hx]
        have hnot : ¬ ∀ i, |x i| ≤ w i := hx
        obtain ⟨i, hi⟩ := not_forall.mp hnot
        rw [hlySoftFiniteTent, Finset.prod_eq_zero (Finset.mem_univ i)
          (hly_triangle_tent_eq_zero (le_of_lt (lt_of_not_ge hi)))]
    _ = _ := integral_indicator_one hM

theorem hly_soft_finite_centered_gaussian_physical_box_lower
    (P : Measure (ι → ℝ)) [IsGaussian P]
    (hmean : ∀ i, (∫ x : ι → ℝ, x i ∂P) = 0)
    (σ w : ι → ℝ) (hw : ∀ i, 0 < w i) (hwσ : ∀ i, w i ≤ σ i)
    (hvar : ∀ i, variance (fun x : ι → ℝ => x i) P = (σ i) ^ 2) :
    hlySoftFiniteLower σ w ≤ P.real (hlySoftFinitePhysicalBox w) :=
  (hly_soft_finite_centered_gaussian_expected_tent_lower P hmean σ w hw hwσ hvar).trans
    (hly_soft_finite_expectation_le_physical_box P w hw)

end CriticalRange
