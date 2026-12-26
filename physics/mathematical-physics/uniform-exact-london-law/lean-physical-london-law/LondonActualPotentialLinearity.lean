import LondonActualGroundCompression
import Mathlib.MeasureTheory.Integral.Prod

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Filter
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J]

theorem actual_london_smoothed_component_measurable (ζ Φ:E→ℝ)(hζ:Continuous ζ)
    (hΦ:Continuous Φ)(T:ℝ):
    Measurable (londonSmoothedComponent μ ζ T Φ):=by
  have H:Continuous (fun p:E×E=>londonBlob ζ p.1 T p.2*Φ p.2):=by
    unfold londonBlob
    fun_prop
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem actual_london_physical_potential_measurable (ζ Φ:E→ℝ)(hζ:Continuous ζ)
    (hΦ:Continuous Φ)(T:ℝ)(y:E):
    Measurable (londonPhysicalDefectPotential μ ζ Φ T y):=by
  unfold londonPhysicalDefectPotential
  exact measurable_const.sub ((actual_london_smoothed_component_measurable μ ζ Φ hζ hΦ T).comp
    ((continuous_const.add continuous_id).measurable))

theorem actual_london_blob_nonnegative (ζ:E→ℝ)(hζ:∀x,0≤ζ x)(u:E){T:ℝ}(hT:0<T)(x:E):
    0≤londonBlob ζ u T x:=by
  unfold londonBlob
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hT.le _)) (hζ _)

theorem actual_london_smoothed_integrable (ζ Φ:E→ℝ)(hζ:Integrable ζ μ)
    (hΦ:Continuous Φ){T:ℝ}(hT:0<T){A:ℝ}(hBound:∀x,|Φ x|≤A)(u:E):
    Integrable (fun x=>londonBlob ζ u T x*Φ x) μ:=by
  have hI:=actual_london_blob_integrable μ ζ u hT hζ
  change Integrable (londonBlob ζ u T * Φ) μ
  apply (hI.norm.mul_const A).mono' (hI.1.mul hΦ.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖londonBlob ζ u T x*Φ x‖≤‖londonBlob ζ u T x‖*A
  rw [norm_mul,Real.norm_eq_abs (Φ x)]
  exact mul_le_mul_of_nonneg_left (hBound x) (norm_nonneg _)

theorem actual_london_smoothed_bounded (hDim:Module.finrank ℝ E=3)
    (ζ Φ:E→ℝ)(hζ:Integrable ζ μ)(hMass:(∫x,ζ x ∂μ)=1)
    (hPos:∀x,0≤ζ x)(hΦ:Continuous Φ){T:ℝ}(hT:0<T){A:ℝ}
    (hA:0≤A)(hBound:∀x,|Φ x|≤A)(u:E):
    |londonSmoothedComponent μ ζ T Φ u|≤A := by
  have hI:=actual_london_blob_integrable μ ζ u hT hζ
  have hProd:=actual_london_smoothed_integrable μ ζ Φ hζ hΦ hT hBound u
  have hB:(fun x=>|londonBlob ζ u T x*Φ x|)≤(fun x=>A*londonBlob ζ u T x):=by
    intro x
    change |londonBlob ζ u T x*Φ x|≤A*londonBlob ζ u T x
    rw [abs_mul,abs_of_nonneg (actual_london_blob_nonnegative ζ hPos u hT x),mul_comm A]
    exact mul_le_mul_of_nonneg_left (hBound x) (actual_london_blob_nonnegative ζ hPos u hT x)
  have H:=integral_mono hProd.abs (hI.const_mul A) hB
  rw [integral_const_mul,actual_london_blob_mass μ hDim ζ u hT,hMass,mul_one] at H
  exact (abs_integral_le_integral_abs (f:=fun x=>londonBlob ζ u T x*Φ x) (μ:=μ)).trans H

theorem actual_london_single_source_potential_bound (hDim:Module.finrank ℝ E=3)
    (ζ Φ:E→ℝ)(hζ:Integrable ζ μ)(hMass:(∫x,ζ x ∂μ)=1)
    (hPos:∀x,0≤ζ x)(hΦ:Continuous Φ){T:ℝ}(hT:0<T){A:ℝ}
    (hA:0≤A)(hBound:∀x,|Φ x|≤A)(y x:E):
    |londonPhysicalDefectPotential μ ζ Φ T y x|≤2*A:=by
  unfold londonPhysicalDefectPotential
  exact (abs_sub _ _).trans (by linarith only [
    actual_london_smoothed_bounded μ hDim ζ Φ hζ hMass hPos hΦ hT hA hBound y,
    actual_london_smoothed_bounded μ hDim ζ Φ hζ hMass hPos hΦ hT hA hBound (y+x)])

/-- Actual finite sum of source potentials commutes with the literal
smearing and neutral potential difference. -/
theorem actual_london_source_sum_smoothed (ζ:E→ℝ)(Φ:J→E→ℝ)(hζ:Integrable ζ μ)
    (hΦ:∀j,Continuous (Φ j)){T:ℝ}(hT:0<T)(A:J→ℝ)(hBound:∀j x,|Φ j x|≤A j)(u:E):
    londonSmoothedComponent μ ζ T (fun x=>∑j,Φ j x) u=
      ∑j,londonSmoothedComponent μ ζ T (Φ j) u:=by
  unfold londonSmoothedComponent
  simp_rw [Finset.mul_sum]
  exact integral_finset_sum _ (fun j _=>actual_london_smoothed_integrable μ ζ (Φ j)
    hζ (hΦ j) hT (hBound j) u)

theorem actual_london_source_sum_potential (ζ:E→ℝ)(Φ:J→E→ℝ)(hζ:Integrable ζ μ)
    (hΦ:∀j,Continuous (Φ j)){T:ℝ}(hT:0<T)(A:J→ℝ)(hBound:∀j x,|Φ j x|≤A j)(y x:E):
    londonPhysicalDefectPotential μ ζ (fun x=>∑j,Φ j x) T y x=
      ∑j,londonPhysicalDefectPotential μ ζ (Φ j) T y x:=by
  unfold londonPhysicalDefectPotential
  rw [actual_london_source_sum_smoothed μ ζ Φ hζ hΦ hT A hBound y,
    actual_london_source_sum_smoothed μ ζ Φ hζ hΦ hT A hBound (y+x),Finset.sum_sub_distrib]

#print axioms actual_london_smoothed_component_measurable
#print axioms actual_london_physical_potential_measurable
#print axioms actual_london_blob_nonnegative
#print axioms actual_london_smoothed_integrable
#print axioms actual_london_smoothed_bounded
#print axioms actual_london_single_source_potential_bound
#print axioms actual_london_source_sum_smoothed
#print axioms actual_london_source_sum_potential
end
end LondonLower
