import LondonActualUnitBlobPotential

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonSmearPotential (ζ:E→ℝ)(y:E)(r:ℝ)(x:E):ℝ:=
  ∫z,londonBlob ζ y r z*londonCoulombKernel x z ∂μ

theorem actual_london_smeared_coulomb_kernel_scale (x y z:E){r:ℝ}(hr:0<r):
    londonCoulombKernel x z=r⁻¹*londonCoulombKernel (r⁻¹ • (x-y)) (r⁻¹ • (z-y)) :=by
  unfold londonCoulombKernel
  rw [←smul_sub,show x-y-(z-y)=x-z by abel,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  by_cases hz:‖x-z‖=0
  · simp [hz]
  · field_simp [hr.ne',hz]

/-- Exact physical scaling, including the removable null-diagonal
value and actual integrability, of the unit blob Coulomb potential. -/
theorem actual_london_smear_potential_scale
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(x y:E){r:ℝ}(hr:0<r)
    (hI:Integrable (fun z=>ζ z*londonCoulombKernel (r⁻¹ • (x-y)) z) μ):
    Integrable (fun z=>londonBlob ζ y r z*londonCoulombKernel x z) μ ∧
      londonSmearPotential μ ζ y r x=r⁻¹*londonUnitBlobPotential μ ζ (r⁻¹ • (x-y)):=by
  let F:=fun z=>ζ z*londonCoulombKernel (r⁻¹ • (x-y)) z
  have hEq:(fun z=>londonBlob ζ y r z*londonCoulombKernel x z)=
      fun z=>(r^4)⁻¹*F (r⁻¹ • (z-y)):=by
    funext z
    rw [actual_london_smeared_coulomb_kernel_scale x y z hr]
    unfold londonBlob F
    field_simp [hr.ne']
  refine ⟨?_,?_⟩
  · rw [hEq]
    have h:Integrable (fun z=>F (r⁻¹ • z)) μ:=hI.comp_smul (inv_ne_zero hr.ne')
    have H:Integrable (fun z=>F (r⁻¹ • (z-y))) μ:=by
      simpa [Function.comp_def] using h.comp_sub_right y
    exact H.const_mul _
  · unfold londonSmearPotential londonUnitBlobPotential
    rw [hEq,integral_const_mul]
    rw [←integral_add_left_eq_self y (μ:=μ) (f:=fun z=>F (r⁻¹ • (z-y)))]
    simp only [add_sub_cancel_left]
    rw [Measure.integral_comp_inv_smul_of_nonneg μ F hr.le,hDim,smul_eq_mul]
    change (r^4)⁻¹*(r^3*(∫z,F z ∂μ))=r⁻¹*(∫z,F z ∂μ)
    field_simp [hr.ne']

theorem actual_london_smear_potential_bound
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(hζ:Measurable ζ)
    (hζint:Integrable ζ μ)(hMass:(∫z,ζ z ∂μ)=1)(hPos:∀z,0≤ζ z)
    {B:ℝ}(hB:0≤B)(hCap:∀z,ζ z≤B)(x y:E){r:ℝ}(hr:0<r):
    Integrable (fun z=>londonBlob ζ y r z*londonCoulombKernel x z) μ ∧
    0≤londonSmearPotential μ ζ y r x ∧
    londonSmearPotential μ ζ y r x≤r⁻¹*(1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1)):=by
  have H:=actual_london_unit_blob_potential_bound μ hDim ζ hζ hζint hMass hPos hB hCap (r⁻¹ • (x-y))
  have S:=actual_london_smear_potential_scale μ hDim ζ x y hr H.1
  refine ⟨S.1,?_,?_⟩
  · rw [S.2];exact mul_nonneg (inv_nonneg.mpr hr.le) H.2.1
  · rw [S.2];exact mul_le_mul_of_nonneg_left H.2.2 (inv_nonneg.mpr hr.le)

#print axioms actual_london_smeared_coulomb_kernel_scale
#print axioms actual_london_smear_potential_scale
#print axioms actual_london_smear_potential_bound
end
end LondonLower
