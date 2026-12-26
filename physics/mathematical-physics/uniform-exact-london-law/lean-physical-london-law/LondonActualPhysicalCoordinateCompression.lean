import LondonActualFiniteTensorSiteOperators
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J] [DecidableEq J]

def londonPhysicalCoordinateMatrix (u:J→Lp ℝ 2 μ)(χ:E→ℝ)(hχ:Measurable χ){ell:ℝ}
    (hEll:0≤ell)(hB:∀x,|χ x|≤ell)(i j:J):ℝ:=
  ⟪u i,londonBoundedScalarL2 μ χ hχ hEll hB (u j)⟫_ℝ

lemma london_physical_coordinate_pairing (u v:Lp ℝ 2 μ)(χ:E→ℝ)(hχ:Measurable χ){ell:ℝ}
    (hEll:0≤ell)(hB:∀x,|χ x|≤ell):
    ⟪u,londonBoundedScalarL2 μ χ hχ hEll hB v⟫_ℝ=∫x:E,χ x*u x*v x ∂μ:=by
  rw [←london_l2_mass_pairing]
  apply integral_congr_ae
  filter_upwards [(london_bounded_scalar_multiplier_memLp μ χ hχ hEll hB v).coeFn_toLp] with x hx
  change londonBoundedScalarL2 μ χ hχ hEll hB v x=_ at hx
  rw [hx,smul_eq_mul]
  ring

lemma london_physical_coordinate_matrix_symm (u:J→Lp ℝ 2 μ)(χ:E→ℝ)(hχ:Measurable χ){ell:ℝ}
    (hEll:0≤ell)(hB:∀x,|χ x|≤ell)(i j:J):
    londonPhysicalCoordinateMatrix μ u χ hχ hEll hB i j=londonPhysicalCoordinateMatrix μ u χ hχ hEll hB j i:=by
  unfold londonPhysicalCoordinateMatrix
  rw [london_physical_coordinate_pairing,london_physical_coordinate_pairing]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- The finite actual coordinate matrix is an orthonormal compression
of literal bounded physical multiplication. Its norm bound follows
from the genuine L² operator and Bessel, not entrywise sums. -/
theorem actual_london_physical_coordinate_compression (u:J→Lp ℝ 2 μ)
    (hOrtho:∀i j,⟪u i,u j⟫_ℝ=if i=j then 1 else 0)
    (χ:E→ℝ)(hχ:Measurable χ){ell:ℝ}(hEll:0≤ell)(hB:∀x,|χ x|≤ell)(f:J→ℝ):
    (∑i:J,(∑j:J,londonPhysicalCoordinateMatrix μ u χ hχ hEll hB i j*f j)^2)≤ell^2*∑i:J,(f i)^2:=by
  let v:=∑j:J,f j•u j
  let M:Lp ℝ 2 μ→ₗ[ℝ]Lp ℝ 2 μ:=londonBoundedScalarL2Linear μ χ hχ hEll hB
  have hv:‖v‖^2=∑j:J,(f j)^2:=by
    rw [←real_inner_self_eq_norm_sq]
    unfold v
    rw [sum_inner]
    apply Finset.sum_congr rfl;intro i _
    rw [real_inner_smul_left,inner_sum,Finset.mul_sum]
    simp_rw [real_inner_smul_right,hOrtho]
    rw [show (∑j:J,f i*(f j*(if i=j then 1 else 0)))=∑j:J,if i=j then f i*f j else 0 by
      apply Finset.sum_congr rfl;intro j _;split <;> ring]
    simp [Finset.sum_ite_eq,pow_two]
  have hRow(i:J):(∑j:J,londonPhysicalCoordinateMatrix μ u χ hχ hEll hB i j*f j)=⟪u i,M v⟫_ℝ:=by
    unfold londonPhysicalCoordinateMatrix v
    rw [_root_.map_sum,inner_sum]
    simp_rw [map_smul,real_inner_smul_right]
    apply Finset.sum_congr rfl;intro j _
    change _=f j*⟪u i,londonBoundedScalarL2 μ χ hχ hEll hB (u j)⟫_ℝ
    ring
  have hNorm:‖M v‖≤ell*‖v‖:=london_bounded_scalar_l2_norm μ χ hχ hEll hB v
  have hN:=pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  rw [mul_pow,hv] at hN
  simp_rw [hRow]
  have bessel:=((orthonormal_iff_ite.mpr hOrtho):Orthonormal ℝ u).sum_inner_products_le (s:=Finset.univ) (M v)
  simp only [Real.norm_eq_abs,sq_abs] at bessel
  exact bessel.trans hN

#print axioms actual_london_physical_coordinate_compression
end
end LondonLower
