import LLLLandauTwist
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
namespace LLLCharge
noncomputable section
open MeasureTheory Set

def landauLineMeasure (L : ℝ) : Measure ℝ := volume.restrict (Ioc 0 L)
def landauSquareMeasure (L : ℝ) : Measure (ℝ × ℝ) :=
  (landauLineMeasure L).prod (landauLineMeasure L)

instance (L : ℝ) : IsFiniteMeasure (landauLineMeasure L) := by
  unfold landauLineMeasure
  exact isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

instance (L : ℝ) : IsFiniteMeasure (landauSquareMeasure L) := by
  unfold landauSquareMeasure
  infer_instance

theorem landau_square_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Continuous f) (L : ℝ) :
    Integrable f (landauSquareMeasure L) := by
  unfold landauSquareMeasure landauLineMeasure
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

def landauPdx (J : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ J p (1,0)
def landauPdy (J : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ J p (0,1)

theorem landau_pdx_cont {J : ℝ × ℝ → ℝ} (hJ : ContDiff ℝ 1 J) :
    Continuous (landauPdx J) :=
  (hJ.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem landau_pdy_cont {J : ℝ × ℝ → ℝ} (hJ : ContDiff ℝ 1 J) :
    Continuous (landauPdy J) :=
  (hJ.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem landau_pdx_deriv {J : ℝ × ℝ → ℝ} (hJ : ContDiff ℝ 1 J) (x y : ℝ) :
    deriv (fun t : ℝ => J (t,y)) x = landauPdx J (x,y) := by
  have h := (hJ.differentiable (by norm_num) (x,y)).hasFDerivAt
  have H : HasDerivAt (fun t : ℝ => (t,y)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (h.comp_hasDerivAt x H).deriv

theorem landau_pdy_deriv {J : ℝ × ℝ → ℝ} (hJ : ContDiff ℝ 1 J) (x y : ℝ) :
    deriv (fun t : ℝ => J (x,t)) y = landauPdy J (x,y) := by
  have h := (hJ.differentiable (by norm_num) (x,y)).hasFDerivAt
  have H : HasDerivAt (fun t : ℝ => (x,t)) (0,1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (h.comp_hasDerivAt y H).deriv

theorem landau_integral_pdx_zero {J : ℝ × ℝ → ℝ} (hJ : ContDiff ℝ 1 J)
    {L : ℝ} (hL : 0≤L) (hperiod : ∀ y, J (L,y)=J (0,y)) :
    ∫ p, landauPdx J p ∂landauSquareMeasure L = 0 := by
  have hInt := landau_square_integrable (landau_pdx_cont hJ) L
  unfold landauSquareMeasure at hInt ⊢
  rw [integral_prod _ hInt]
  rw [integral_integral_swap (f := fun x y => landauPdx J (x,y)) hInt]
  have E (y : ℝ) : ∫ x, landauPdx J (x,y) ∂landauLineMeasure L = 0 := by
    unfold landauLineMeasure
    rw [← intervalIntegral.integral_of_le hL]
    rw [intervalIntegral.integral_deriv_eq_sub' (fun x => J (x,y))]
    · rw [hperiod, sub_self]
    · funext x; exact landau_pdx_deriv hJ x y
    · intro x _; exact (hJ.differentiable (by norm_num)).differentiableAt.comp x (differentiableAt_id.prodMk (differentiableAt_const _))
    · exact ((landau_pdx_cont hJ).comp (continuous_id.prodMk continuous_const)).continuousOn
  simp only [E, integral_zero]

theorem landau_integral_pdy_zero {J : ℝ × ℝ → ℝ} (hJ : ContDiff ℝ 1 J)
    {L : ℝ} (hL : 0≤L) (hperiod : ∀ x, J (x,L)=J (x,0)) :
    ∫ p, landauPdy J p ∂landauSquareMeasure L = 0 := by
  have hInt := landau_square_integrable (landau_pdy_cont hJ) L
  unfold landauSquareMeasure at hInt ⊢
  rw [integral_prod _ hInt]
  have E (x : ℝ) : ∫ y, landauPdy J (x,y) ∂landauLineMeasure L = 0 := by
    unfold landauLineMeasure
    rw [← intervalIntegral.integral_of_le hL]
    rw [intervalIntegral.integral_deriv_eq_sub' (fun y => J (x,y))]
    · rw [hperiod, sub_self]
    · funext y; exact landau_pdy_deriv hJ x y
    · intro y _; exact (hJ.differentiable (by norm_num)).differentiableAt.comp y ((differentiableAt_const _).prodMk differentiableAt_id)
    · exact ((landau_pdy_cont hJ).comp (continuous_const.prodMk continuous_id)).continuousOn
  simp only [E, integral_zero]

#print axioms landau_square_integrable
#print axioms landau_integral_pdx_zero
#print axioms landau_integral_pdy_zero
end
end LLLCharge
