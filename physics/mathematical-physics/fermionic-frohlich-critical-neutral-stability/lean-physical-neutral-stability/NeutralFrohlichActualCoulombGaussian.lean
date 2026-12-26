import NeutralFrohlichActualScaledShortFrame
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! The actual Gaussian/Laplace integrals for the physical R³
Coulomb convolution. Lebesgue coordinates are volume preserving. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
namespace NeutralFrohlichGram

theorem actual_phys_gaussian_integral (a : ℝ) (ha:0<a) :
    (∫ x : PhysSpace,Real.exp (-a*‖x‖^2))=(Real.sqrt (Real.pi/a))^3 := by
  let e := EuclideanSpace.measurableEquiv (Fin 3)
  have he := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).symm _
  rw [←he.integral_comp e.symm.measurableEmbedding]
  have h (x : Fin 3→ℝ) : ‖e.symm x‖^2=∑ i,(x i)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  change (∫ x : Fin 3→ℝ,Real.exp (-a*‖e.symm x‖^2))=_
  simp_rw [h,Finset.mul_sum,Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_pow (ι:=Fin 3) (fun x : ℝ=>Real.exp (-a*x^2))]
  simp only [Fintype.card_fin,←neg_mul]
  rw [integral_gaussian]

theorem actual_phys_gaussian_integrable (a : ℝ) (ha:0<a) :
    Integrable (fun x : PhysSpace=>Real.exp (-a*‖x‖^2)) volume := by
  by_contra hn
  have h := actual_phys_gaussian_integral a ha
  rw [integral_undef hn] at h
  exact (ne_of_gt (by positivity : 0<(Real.sqrt (Real.pi/a))^3)) h.symm

theorem actual_phys_gaussian_lintegral (a : ℝ) (ha:0<a) :
    (∫⁻ x : PhysSpace,ENNReal.ofReal (Real.exp (-a*‖x‖^2)))=
      ENNReal.ofReal ((Real.sqrt (Real.pi/a))^3) := by
  rw [←ofReal_integral_eq_lintegral_ofReal (actual_phys_gaussian_integrable a ha)
    (Eventually.of_forall fun _=>Real.exp_nonneg _),actual_phys_gaussian_integral a ha]

theorem actual_laplace_square_integral (b : ℝ) (hb:0<b) :
    (∫ t : ℝ in Ioi 0,t*Real.exp (-(b*t)))=b⁻¹^2 := by
  have h:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=b) (by norm_num) hb
  norm_num [Real.rpow_one,Real.rpow_natCast,Real.Gamma_nat_eq_factorial] at h
  rw [←one_div] at *
  simpa using h

theorem actual_laplace_square_integrable (b : ℝ) (hb:0<b) :
    IntegrableOn (fun t : ℝ=>t*Real.exp (-(b*t))) (Ioi 0) := by
  by_contra hn
  have h := actual_laplace_square_integral b hb
  rw [integral_undef hn] at h
  exact (ne_of_gt (by positivity : 0<b⁻¹^2)) h.symm

theorem actual_laplace_square_lintegral (b : ℝ) (hb:0<b) :
    (∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (t*Real.exp (-(b*t))))=
      ENNReal.ofReal b⁻¹^2 := by
  rw [←ofReal_integral_eq_lintegral_ofReal (actual_laplace_square_integrable b hb)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ ht=>mul_nonneg ht.le (Real.exp_nonneg _))),
    actual_laplace_square_integral b hb]
  exact ENNReal.ofReal_pow (inv_nonneg.mpr hb.le) 2

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_phys_gaussian_integral
#print axioms NeutralFrohlichGram.actual_phys_gaussian_integrable
#print axioms NeutralFrohlichGram.actual_phys_gaussian_lintegral
#print axioms NeutralFrohlichGram.actual_laplace_square_integral
#print axioms NeutralFrohlichGram.actual_laplace_square_integrable
#print axioms NeutralFrohlichGram.actual_laplace_square_lintegral
