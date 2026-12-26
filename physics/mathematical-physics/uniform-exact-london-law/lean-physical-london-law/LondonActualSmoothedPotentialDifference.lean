import LondonActualSmoothedDerivative

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Metric Set Filter
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {K:Type*} [Fintype K] {S:Type*} [Fintype S] [DecidableEq S]

/-- Real physical gradient coordinates in an actual orthonormal basis. -/
def londonGradientCoords (b:OrthonormalBasis K ℝ E)(grad:E→E)(x:E)(k:K):ℝ:=
  inner ℝ (b k) (grad x)

theorem actual_london_smoothed_directional_rows (b:OrthonormalBasis K ℝ E)
    (ζ:E→ℝ)(hζ:Continuous ζ)(hζsq:Integrable (fun x=>(ζ x)^2) μ)
    {T:ℝ}(hT:0<T)(grad:E→E)(hg:MemLp grad 2 μ)(u v:E):
    (∫x,londonBlob ζ u T x*inner ℝ (grad x) v ∂μ)=
      ∑k,inner ℝ (b k) v*londonSmoothedComponent μ ζ T (fun x=>londonGradientCoords b grad x k) u := by
  have hzcont:Continuous (londonBlob ζ u T):=by unfold londonBlob;fun_prop
  have hz:MemLp (londonBlob ζ u T) 2 μ:=
    (memLp_two_iff_integrable_sq hzcont.aestronglyMeasurable).2
      (actual_london_blob_square_integrable μ ζ u hT hζsq)
  have H1(k:K):Integrable (fun x=>londonBlob ζ u T x*londonGradientCoords b grad x k) μ:=
    hz.integrable_mul (hg.const_inner (𝕜:=ℝ) (b k))
  have H2:(fun x=>londonBlob ζ u T x*inner ℝ (grad x) v)=
    fun x=>∑k,inner ℝ (b k) v*(londonBlob ζ u T x*londonGradientCoords b grad x k):=by
    funext x
    rw [←b.sum_inner_mul_inner (grad x) v,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold londonGradientCoords
    rw [real_inner_comm (grad x) (b k)]
    ring
  rw [H2,integral_finset_sum _ (fun k _=>(H1 k).const_mul _)]
  simp only [integral_const_mul,londonSmoothedComponent]

/-- The derivative of the true translated convolution has magnitude
bounded by the genuine local radius times the length of the direction. -/
theorem actual_london_smoothed_directional_local_bound (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis K ℝ E)(ζ:E→ℝ)(hζ:Continuous ζ)
    (hζsq:Integrable (fun x=>(ζ x)^2) μ)
    {T ell:ℝ}(hT:0<T)(hSupp:∀z,1≤‖z‖→ζ z=0)
    (grad:E→E)(hg:MemLp grad 2 μ)(y u v:E)(hu:u∈ball y ell):
    |∫x,londonBlob ζ u T x*inner ℝ (grad x) v ∂μ|≤
      ‖v‖*londonSmoothedRadius μ ζ T ell (londonGradientCoords b grad) y := by
  let F:=londonGradientCoords b grad
  let t:=londonSmoothedRadius μ ζ T ell F y
  have H:=actual_london_smoothed_field_square μ hDim ζ hζ hζsq hT hSupp F
    (fun k=>hg.const_inner (𝕜:=ℝ) (b k)) y u hu
  rw [←actual_london_smoothed_radius_square μ ζ hT F y] at H
  rw [actual_london_smoothed_directional_rows μ b ζ hζ hζsq hT grad hg u v]
  have H1:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k=>inner ℝ (b k) v)
    (fun k=>londonSmoothedComponent μ ζ T (fun x=>F x k) u)
  rw [b.sum_sq_inner_right] at H1
  have H2:(∑k,londonSmoothedComponent μ ζ T (fun x=>F x k) u ^ 2)≤t^2:=H
  have H3:=H1.trans (mul_le_mul_of_nonneg_left H2 (sq_nonneg ‖v‖))
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  simpa only [sq_abs,mul_pow,t,F] using H3

/-- Actual local neutral potential difference bounded by the common
L² defect-field budget, not an assumed pointwise gradient bound. -/
theorem actual_london_smoothed_potential_difference (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis K ℝ E)(ζ Φ:E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hζint:Integrable ζ μ)(hζsq:Integrable (fun x=>(ζ x)^2) μ)
    {T ell:ℝ}(hT:0<T)(hEll:0<ell)(hSupp:∀z,1≤‖z‖→ζ z=0)
    (hΦ:Continuous Φ)(hgrad:Continuous grad)(hGradL2:MemLp grad 2 μ)
    (hDeriv:∀x,HasFDerivAt Φ (innerSL ℝ (grad x)) x)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hBound:∀x,‖Φ x‖≤B)(hGBound:∀x,‖grad x‖≤C)
    (y v:E)(hv:‖v‖<ell):
    |londonSmoothedComponent μ ζ T Φ y-londonSmoothedComponent μ ζ T Φ (y+v)|≤
      ell*londonSmoothedRadius μ ζ T ell (londonGradientCoords b grad) y := by
  let f:=fun a:ℝ=>londonSmoothedComponent μ ζ T Φ (y+a • v)
  let d:=fun a:ℝ=>∫x,londonBlob ζ (y+a • v) T x*inner ℝ (grad x) v ∂μ
  let r:=londonSmoothedRadius μ ζ T ell (londonGradientCoords b grad) y
  have hr:0≤r:=Real.sqrt_nonneg _
  have hD(a:ℝ):HasDerivAt f (d a) a:=
    actual_london_smoothed_line_derivative μ ζ Φ grad hζ hζint hT hΦ hgrad
      hDeriv hB hC hBound hGBound y v a
  have hM(a:ℝ)(ha:a∈Ico (0:ℝ) 1):‖d a‖≤ell*r:=by
    have hball:y+a • v∈ball y ell:=by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha.2.le).trans_lt hv
    have H:=actual_london_smoothed_directional_local_bound μ hDim b ζ hζ hζsq hT hSupp grad hGradL2 y (y+a • v) v hball
    rw [Real.norm_eq_abs]
    exact H.trans (mul_le_mul_of_nonneg_right hv.le hr)
  have H:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun a _=>(hD a).hasDerivWithinAt) hM
  simpa [f,r,Real.norm_eq_abs,abs_sub_comm] using H

#print axioms actual_london_smoothed_directional_rows
#print axioms actual_london_smoothed_directional_local_bound
#print axioms actual_london_smoothed_potential_difference
end
end LondonLower
