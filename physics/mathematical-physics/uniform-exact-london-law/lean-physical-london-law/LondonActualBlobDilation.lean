import LondonActualIMSLowerMain
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Metric
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Normalized physical 3D translate and dilation of a real blob. -/
def londonBlob (ζ:E→ℝ)(y:E)(r:ℝ)(x:E):ℝ:=(r^3)⁻¹*ζ (r⁻¹ • (x-y))

theorem actual_london_blob_support (ζ:E→ℝ)(y:E){r:ℝ}(hr:0<r)
    (hζ:∀z,1≤‖z‖→ζ z=0)(x:E)(hx:x∉ball y r):londonBlob ζ y r x=0:=by
  have H:r≤‖x-y‖:=by
    simpa [Metric.mem_ball,dist_eq_norm] using not_lt.mp (show ¬dist x y<r from hx)
  have H1:1≤‖r⁻¹ • (x-y)‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    have HH:=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hr.le)
    simpa [hr.ne'] using HH
  simp [londonBlob,hζ _ H1]

theorem actual_london_blob_mass (hDim:Module.finrank ℝ E=3) (ζ:E→ℝ)(y:E){r:ℝ}(hr:0<r):
    ∫ x,londonBlob ζ y r x ∂μ=∫ x,ζ x ∂μ:=by
  unfold londonBlob
  rw [integral_const_mul]
  rw [integral_sub_right_eq_self (fun x=>ζ (r⁻¹ • x)) y]
  rw [Measure.integral_comp_inv_smul_of_nonneg μ ζ hr.le,hDim,smul_eq_mul]
  field_simp [hr.ne']

theorem actual_london_blob_square (hDim:Module.finrank ℝ E=3) (ζ:E→ℝ)(y:E){r:ℝ}(hr:0<r):
    ∫ x,(londonBlob ζ y r x)^2 ∂μ=(r^3)⁻¹*(∫ x,(ζ x)^2 ∂μ):=by
  unfold londonBlob
  simp_rw [mul_pow]
  rw [integral_const_mul]
  rw [integral_sub_right_eq_self (fun x=>(ζ (r⁻¹ • x))^2) y]
  rw [Measure.integral_comp_inv_smul_of_nonneg μ (fun x=>(ζ x)^2) hr.le,hDim,smul_eq_mul]
  field_simp [hr.ne']
  <;> ring

theorem actual_london_blob_square_integrable (ζ:E→ℝ)(y:E){r:ℝ}(hr:0<r)
    (hζ:Integrable (fun x=>(ζ x)^2) μ):Integrable (fun x=>(londonBlob ζ y r x)^2) μ:=by
  have h:=hζ.comp_smul (inv_ne_zero hr.ne')
  have h1:Integrable (fun x=>(ζ (r⁻¹ • (x-y)))^2) μ:=by
    simpa [Function.comp_def] using h.comp_sub_right y
  unfold londonBlob
  simp_rw [mul_pow]
  exact h1.const_mul _

#print axioms actual_london_blob_support
#print axioms actual_london_blob_mass
#print axioms actual_london_blob_square
#print axioms actual_london_blob_square_integrable
end
end LondonLower
