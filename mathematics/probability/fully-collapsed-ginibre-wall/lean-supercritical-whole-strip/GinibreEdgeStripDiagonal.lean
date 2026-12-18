import GinibreEdgeMarks
import Mathlib.MeasureTheory.Measure.WithDensity

open NormedSpace MeasureTheory Filter Set Matrix
open scoped ENNReal Topology Real Matrix ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

theorem edgeRawEval_diag (n : ℕ) (v : ℝ) :
    (edgeProjectionKernel n v v).re = ‖edgeRawEval n v‖^2 := by
  rw [← edgeRawEval_inner]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem edgeKernel_diag_nonneg (n : ℕ) (a : ℝ) (ha : Real.sqrt 2 < a) (z : ℝ × ℝ) :
    0 ≤ (edgePhysicalK n a z z).re := by
  unfold edgePhysicalK
  rw [edgeKernel_actual_scaled n a _ _ _ _ ha,bulkKernelFinite_pairing,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (edgeScale_pos n).le ((bulkKernelPairing n (Real.sqrt 2) a).diagonal_nonneg _)

theorem edgeKernel_diag_supercritical (n : ℕ) (a u v : ℝ) (ha : Real.sqrt 2 < a) (hu : 0 ≤ u) :
    (edgeKernelFinite n a u v u v).re ≤
      (bulkPositiveBound a 2)⁻¹ * Real.exp (-2*(a-Real.sqrt 2)*u) * (edgeProjectionKernel n v v).re := by
  let E := edgeTranslationStar n u (edgeRawEval n v)
  let T := edgeGram n a
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  have hE := edgeTranslationStar_bound n u (edgeRawEval n v)
  rw [abs_of_nonneg hu] at hE
  change ‖E‖ ≤ _ at hE
  have hInv := bulkCoercive_inverse_bound T c hc (edgeGram_coercive n a ha) E
  have hRe := (Complex.re_le_norm ⟪E,Ring.inverse T E⟫_ℂ).trans
    (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have hF : 0 ≤ bulkFactor n a u := Real.exp_pos _ |>.le
  have hEF : bulkFactor n a u * ‖E‖ ≤ Real.exp (-(a-√2)*u) * ‖edgeRawEval n v‖ := by
    unfold bulkFactor
    refine (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc, ← Real.exp_add]
    gcongr
    have hx : 0 ≤ u^2/(2*bulkN n) := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (bulkN_pos n).le)
    linarith
  change (((bulkFactor n a u * bulkFactor n a u : ℝ):ℂ) * ⟪E,Ring.inverse T E⟫_ℂ).re ≤ _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,edgeRawEval_diag]
  calc
    _ ≤ (bulkFactor n a u)^2 * (‖E‖*(c⁻¹*‖E‖)) := by
      rw [pow_two]
      gcongr
      exact hRe.trans (mul_le_mul_of_nonneg_left hInv (norm_nonneg _))
    _ = c⁻¹*(bulkFactor n a u * ‖E‖)^2 := by ring
    _ ≤ c⁻¹*(Real.exp (-(a-√2)*u) * ‖edgeRawEval n v‖)^2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show (2:ℝ)* (-(a-√2)*u) = -2*(a-√2)*u by ring]
      unfold c
      ring

def edgeDiagMeasure (n : ℕ) (a : ℝ) : Measure (ℝ × ℝ) :=
  bulkHalfPlane.withDensity (fun z => ENNReal.ofReal (edgePhysicalK n a z z).re)

def edgeUnmarkedDiagMeasure (n : ℕ) : Measure ℝ :=
  volume.withDensity (fun v => ENNReal.ofReal ((edgeProjectionKernel n v v).re))

def edgeNormalEnvelope (a : ℝ) : Measure ℝ :=
  volume.withDensity (fun u => ENNReal.ofReal ((bulkPositiveBound a 2)⁻¹ * Real.exp (-2*(a-Real.sqrt 2)*u)))

theorem edge_supercritical_diag_rectangle (n : ℕ) (a : ℝ) (ha : Real.sqrt 2 < a)
    (U V : Set ℝ) (hU : MeasurableSet U) (hV : MeasurableSet V) (hu : U ⊆ Ici 0) :
    edgeDiagMeasure n a (U ×ˢ V) ≤ edgeNormalEnvelope a U * edgeUnmarkedDiagMeasure n V := by
  unfold edgeDiagMeasure edgeNormalEnvelope edgeUnmarkedDiagMeasure
  rw [withDensity_apply _ (hU.prod hV),withDensity_apply _ hU,withDensity_apply _ hV]
  unfold bulkHalfPlane
  rw [← Measure.prod_restrict]
  have heu : (volume.restrict (Ioi (0:ℝ))).restrict U = volume.restrict U := by
    rw [Measure.restrict_restrict hU]
    apply Measure.restrict_congr_set
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx
    apply propext
    change (x ∈ U ∧ 0 < x) ↔ x ∈ U
    exact and_iff_left_of_imp (fun h => lt_of_le_of_ne (hu h) (Ne.symm hx))
  rw [heu]
  have hψ : Measurable (fun u : ℝ => ENNReal.ofReal ((bulkPositiveBound a 2)⁻¹ *
      Real.exp (-2*(a-Real.sqrt 2)*u))) := by fun_prop
  have hφ : Measurable (fun v : ℝ => ENNReal.ofReal ((edgeProjectionKernel n v v).re)) := by
    simp_rw [edgeRawEval_diag]
    exact ((edgeRawEval_continuous n).norm.pow 2).measurable.ennreal_ofReal
  refine le_trans ?_ (le_of_eq (lintegral_prod_mul hψ.aemeasurable hφ.aemeasurable))
  apply lintegral_mono_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict U)
    (ν := volume.restrict V)).ae (ae_restrict_mem hU)] with z hz
  have hA : 0 ≤ (bulkPositiveBound a 2)⁻¹ * Real.exp (-2 * (a - √2) * z.1) :=
    mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [← ENNReal.ofReal_mul hA]
  exact ENNReal.ofReal_le_ofReal (edgeKernel_diag_supercritical n a z.1 z.2 ha (hu hz))

#print axioms edgeKernel_diag_supercritical
#print axioms edge_supercritical_diag_rectangle
end
end GinibreWall
