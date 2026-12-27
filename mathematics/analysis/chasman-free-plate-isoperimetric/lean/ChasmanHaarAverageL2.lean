import ChasmanActualOrthogonalH2

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

/-- A jointly measurable family with a uniform actual L² bound defines
a genuine product-space L² field for probability averaging. -/
lemma plate_family_product_memLp {Y X:Type*}[MeasurableSpace Y][MeasurableSpace X]
    (ν:Measure Y)[IsProbabilityMeasure ν](μ:Measure X)[IsFiniteMeasure μ]
    (A:Y→X→ℝ)(hA:Measurable (fun z:Y×X=>A z.1 z.2))
    (hL:∀r,MemLp (A r) 2 μ){M:ℝ}(hM:0≤M)(hB:∀r,(∫x,(A r x)^2 ∂μ)≤M):
    MemLp (fun z:Y×X=>A z.1 z.2) 2 (ν.prod μ):=by
  apply (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).2
  apply (integrable_prod_iff (hA.pow_const 2).aestronglyMeasurable).2
  refine ⟨Eventually.of_forall (fun r=>(hL r).integrable_sq),?_⟩
  have hMeas:AEStronglyMeasurable (fun r=>∫x,‖(A r x)^2‖ ∂μ) ν:=
    ((hA.pow_const 2).norm.aestronglyMeasurable).integral_prod_right'
  apply (integrable_const M).mono' hMeas
  exact Eventually.of_forall (fun r=>by
    have E:(∫x,‖(A r x)^2‖ ∂μ)=∫x,(A r x)^2 ∂μ:=by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x=>Real.norm_of_nonneg (sq_nonneg (A r x)))
    rw [E,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>sq_nonneg _))]
    exact hB r)

def plateProbabilityAverage {Y X:Type*}[MeasurableSpace Y](ν:Measure Y)(A:Y→X→ℝ)(x:X):ℝ:=
  ∫r,A r x ∂ν

/-- Probability averaging is a true L² contraction, proved by scalar
Cauchy–Schwarz on almost every slice and Fubini. -/
theorem plate_probability_average_memLp {Y X:Type*}[MeasurableSpace Y][MeasurableSpace X]
    (ν:Measure Y)[IsProbabilityMeasure ν](μ:Measure X)[IsFiniteMeasure μ]
    (A:Y→X→ℝ)(hA:MemLp (fun z:Y×X=>A z.1 z.2) 2 (ν.prod μ)):
    MemLp (plateProbabilityAverage ν A) 2 μ :=by
  have hAS:AEStronglyMeasurable (plateProbabilityAverage ν A) μ:=
    hA.integrable (by norm_num) |>.integral_prod_right |>.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hAS).2
  have hI:Integrable (fun x=>∫r,(A r x)^2 ∂ν) μ:=hA.integrable_sq.integral_prod_right
  apply hI.mono' (hAS.pow 2)
  filter_upwards [hA.integrable_sq.prod_left_ae,(hA.integrable (by norm_num)).prod_left_ae] with x hxI hxM
  have hAr:MemLp (fun r=>A r x) 2 ν:=(memLp_two_iff_integrable_sq hxM.aestronglyMeasurable).2 hxI
  have H:=actual_plate_integral_square_CS ν (fun r=>A r x) (fun _=>1) hAr (memLp_const _)
  simp only [mul_one,one_pow,integral_const,measureReal_univ_eq_one,smul_eq_mul] at H
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact H

/-- Literal average/test interchange for actual L² families. -/
theorem plate_probability_average_pair {Y X:Type*}[MeasurableSpace Y][MeasurableSpace X]
    (ν:Measure Y)[IsProbabilityMeasure ν](μ:Measure X)[IsFiniteMeasure μ]
    (A:Y→X→ℝ)(hA:MemLp (fun z:Y×X=>A z.1 z.2) 2 (ν.prod μ))
    (g:X→ℝ)(hg:MemLp g 2 μ):
    (∫x,plateProbabilityAverage ν A x*g x ∂μ)=∫r,∫x,A r x*g x ∂μ ∂ν:=by
  have H:Integrable (fun z:Y×X=>A z.1 z.2*g z.2) (ν.prod μ):=
    hA.integrable_mul (hg.comp_snd ν)
  rw [←integral_prod _ H,integral_prod_symm _ H]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by change (∫r,A r x ∂ν)*g x=∫r,A r x*g x ∂ν;rw [integral_mul_const])

#print axioms plate_family_product_memLp
#print axioms plate_probability_average_memLp
#print axioms plate_probability_average_pair
end
end ChasmanFreePlate
