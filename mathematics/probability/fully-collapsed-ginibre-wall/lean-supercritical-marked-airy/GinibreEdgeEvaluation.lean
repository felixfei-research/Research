import GinibreEdgeShiftIdentification
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1500000

def edgeRawEval (n : ℕ) (v : ℝ) : BulkL2 :=
    ∑ j ∈ Finset.range (n+1), (star (edgeHermiteMode n j v)) • (edgePhysicalBasis n j)

def edgeProjectionKernel (n : ℕ) (v w : ℝ) : ℂ :=
    ∑ j ∈ Finset.range (n+1), edgeHermiteMode n j v * star (edgeHermiteMode n j w)

lemma edgeBasis_inner (n i j : ℕ) :
    ⟪edgePhysicalBasis n i,edgePhysicalBasis n j⟫_ℂ = if i=j then 1 else 0 :=
  (orthonormal_iff_ite.mp (edgePhysicalBasis n).orthonormal) i j

lemma edgeRawEval_basis (n : ℕ) (v : ℝ) (j : ℕ) :
    ⟪edgePhysicalBasis n j,edgeRawEval n v⟫_ℂ =
      if j < n+1 then star (edgeHermiteMode n j v) else 0 := by
  unfold edgeRawEval
  simp only [inner_sum,inner_smul_right, edgeBasis_inner]
  by_cases h : j < n+1
  · rw [if_pos h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · intro hj
      exact (hj (Finset.mem_range.mpr h)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have hj : j ≠ i := fun e => h (e ▸ Finset.mem_range.mp hi)
    simp [hj]

theorem edgeRawEval_inner (n : ℕ) (v w : ℝ) :
    ⟪edgeRawEval n v,edgeRawEval n w⟫_ℂ = edgeProjectionKernel n v w := by
  unfold edgeProjectionKernel
  conv_lhs => unfold edgeRawEval
  simp only [sum_inner, inner_smul_left,starRingEnd_apply,star_star]
  apply Finset.sum_congr rfl
  intro j hj
  change _ * ⟪edgePhysicalBasis n j,edgeRawEval n w⟫_ℂ = _
  rw [edgeRawEval_basis,if_pos (Finset.mem_range.mp hj)]

lemma edgeHermiteMode_continuous (n k : ℕ) : Continuous (edgeHermiteMode n k) := by
  unfold edgeHermiteMode bulkHermiteValue pN bulkGaussian
  fun_prop

lemma edgeRawEval_continuous (n : ℕ) : Continuous (edgeRawEval n) := by
  unfold edgeRawEval
  apply continuous_finset_sum
  intro i _
  exact ((continuous_star.comp (edgeHermiteMode_continuous n i)).smul continuous_const)

lemma edgeProjection_coeff (n : ℕ) (f : BulkL2) (j : ℕ) :
    ⟪edgePhysicalBasis n j, edgeProjector n f⟫_ℂ =
      if j < n+1 then ⟪edgePhysicalBasis n j,f⟫_ℂ else 0 := by
  rw [edgePhysicalBasis_eq_old,← HilbertBasis.repr_apply_apply,← HilbertBasis.repr_apply_apply]
  unfold edgeProjector
  rw [bulkDefFiniteCutoff_coeff,bulkThresholdFn,bulkFinR]
  have he : 0 ≤ bulkOscEigen (edgeModelN n) j := by
    unfold bulkOscEigen
    exact div_nonneg (by positivity) (edgeModelN_pos n).le
  simp only [bulk_inv_threshold_iff _ _ (edgeEnergy_pos n) he,edgeThreshold_iff]
  split_ifs <;> simp

lemma edgeBox_basis_coeff (n j : ℕ) (v δ : ℝ) (hδ : 0 < δ) :
    ⟪edgePhysicalBasis n j, bulkBoxMean v δ hδ⟫_ℂ =
      (δ⁻¹ : ℝ) • ∫ x in Ioc v (v+δ), star (edgeHermiteMode n j x) := by
  rw [L2.inner_def,← integral_smul,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have he : ⇑(bulkBoxMean v δ hδ) =ᵐ[volume]
      (Ioc v (v+δ)).indicator (fun _ => ((δ⁻¹:ℝ):ℂ)) := indicatorConstLp_coeFn
  filter_upwards [he,edgePhysicalBasis_ae n j] with x hx hg
  change bulkBoxMean v δ hδ x = _ at hx
  rw [hg,hx]
  by_cases hp : x ∈ Ioc v (v+δ)
  · simp [hp,RCLike.inner_apply,Complex.real_smul, mul_comm]
  · simp [hp]

theorem edgeProjection_box_mean (n : ℕ) (v δ : ℝ) (hδ : 0 < δ) :
    edgeProjector n (bulkBoxMean v δ hδ) = (δ⁻¹ : ℝ) • ∫ x in Ioc v (v+δ), edgeRawEval n x := by
  let B := edgePhysicalBasis n
  apply B.repr.injective
  ext j
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,edgeProjection_coeff,
    edgeBox_basis_coeff]
  have hi : IntegrableOn (edgeRawEval n) (Ioc v (v+δ)) :=
    ((edgeRawEval_continuous n).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  change _ = (innerSL ℂ (B j)) ((δ⁻¹ : ℝ) • ∫ x in Ioc v (v+δ), edgeRawEval n x)
  rw [LinearMapClass.map_smul_of_tower,← (innerSL ℂ (B j)).integral_comp_comm hi]
  change _ = (δ⁻¹ : ℝ) • ∫ x in Ioc v (v+δ), ⟪edgePhysicalBasis n j,edgeRawEval n x⟫_ℂ
  simp_rw [edgeRawEval_basis]
  split_ifs with h
  · rfl
  · simp only [integral_zero,smul_zero]

#print axioms edgeRawEval_inner
#print axioms edgeProjection_box_mean
end
end GinibreWall
