import GinibreEdgeStripTrace

open NormedSpace MeasureTheory Filter Set Matrix
open scoped ENNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

def bulkOriginalChartExpectation (n : ℕ) (y₀ a : ℝ) (F : (Fin (n+1) → ℝ × ℝ) → ℂ) : ℂ :=
  (∫ x : Fin (n+1) → ℝ × ℝ,
    F x * ((dens (bulkN n) (fun i => bulkPhysicalPoint n y₀ a (x i)) : ℝ):ℂ) ∂bulkPhysicalMu (n+1)) /
    (∫ x : Fin (n+1) → ℝ × ℝ,
      ((dens (bulkN n) (fun i => bulkPhysicalPoint n y₀ a (x i)):ℝ):ℂ) ∂bulkPhysicalMu (n+1))

theorem bulkOriginalChartExpectation_det (n : ℕ) (y₀ a : ℝ)
    (F : (Fin (n+1) → ℝ × ℝ) → ℂ) :
    bulkOriginalChartExpectation n y₀ a F =
      ((n+1).factorial:ℂ)⁻¹ *
        ∫ x : Fin (n+1) → ℝ × ℝ, F x * bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x
          ∂bulkPhysicalMu (n+1) := by
  let c : ℂ := (∏ i : Fin (n+1), (bulkModeRowScale n a i:ℂ))^2 *
    (wallGramExp (n+1) (bulkN n) a).det
  have hconst (x : Fin (n+1) → ℝ × ℝ) :
      (dens (bulkN n) (fun i => bulkPhysicalPoint n y₀ a (x i)):ℂ) =
        c * bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x := by
    rw [bulk_actual_wall_density_identity]
    unfold c bulkCorrDet bulkPhysicalK
    ring
  have hc : c ≠ 0 := by
    unfold c
    apply mul_ne_zero
    · apply pow_ne_zero
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact Complex.ofReal_ne_zero.mpr (bulkKernel_officialDensity_factor_pos n a i).ne'
    · exact ((Matrix.isUnit_iff_isUnit_det _).mp (bulkOfficialMatrix_isUnit n y₀ a)).ne_zero
  unfold bulkOriginalChartExpectation
  simp_rw [hconst]
  have hp (x : Fin (n+1) → ℝ × ℝ) : F x *
      (c * bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x) =
      c * (F x * bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x) := by ring
  simp_rw [hp,integral_const_mul]
  rw [bulk_actual_density_total]
  field_simp [hc]

private lemma bulkPlainWeightedMoment_one (n : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ) :
    bulkPlainWeightedMoment n 1 y₀ a h =
      ∫ x : ℝ × ℝ, h x * bulkPhysicalK n y₀ a x x ∂bulkHalfPlane := by
  let E := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ × ℝ)
  have hmp : MeasurePreserving E (bulkPhysicalMu 1) bulkHalfPlane :=
    measurePreserving_piUnique (fun _ : Fin 1 => bulkHalfPlane)
  rw [← hmp.integral_comp']
  unfold bulkPlainWeightedMoment
  apply integral_congr_ae
  filter_upwards [] with x
  unfold bulkCorrDet
  simp [E, Fin.prod_univ_one,Matrix.det_unique,MeasurableEquiv.piUnique,Matrix.of_apply]

theorem bulkOriginalChart_expected_count (n : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ)
    (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1) :
    bulkOriginalChartExpectation n y₀ a (fun x => ∑ i, h (x i)) =
      ∫ x : ℝ × ℝ, h x * bulkPhysicalK n y₀ a x x ∂bulkHalfPlane := by
  rw [bulkOriginalChartExpectation_det]
  simp_rw [Finset.sum_mul]
  have hi (i : Fin (n+1)) : Integrable
      (fun x : Fin (n+1) → ℝ × ℝ => h (x i) * bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x)
      (bulkPhysicalMu (n+1)) := bulkCorrDet_integrable n (n+1) y₀ a _ (hm.comp (measurable_pi_apply i)) (fun _ => hb _)
  rw [integral_finset_sum _ (fun i _ => hi i)]
  have he (i : Fin (n+1)) :
      (∫ x : Fin (n+1) → ℝ × ℝ, h (x i) * bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x
        ∂bulkPhysicalMu (n+1)) =
        (n.factorial:ℂ) * bulkPlainWeightedMoment n 1 y₀ a h := by
    simpa using bulk_subset_average n y₀ a h hm hb ({i} : Finset (Fin (n+1)))
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have heq : ((n+1:ℕ):ℂ) * (n.factorial:ℂ) = ((n+1).factorial:ℂ) := by
    rw [← Nat.cast_mul, ← Nat.factorial_succ]
  rw [← mul_assoc ((n+1:ℕ):ℂ), heq, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (n+1)),one_mul,bulkPlainWeightedMoment_one]

def edgeOriginalChartExpectation (n : ℕ) (a : ℝ) (F : (Fin (n+1) → ℝ × ℝ) → ℂ) : ℂ :=
    bulkOriginalChartExpectation n (Real.sqrt 2) a (F ∘ edgeChartProductEquiv n (n+1))

theorem edgeOriginalChart_expected_count (n : ℕ) (a : ℝ) (ha : Real.sqrt 2 < a)
    (h : ℝ × ℝ → ℂ) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1) :
    edgeOriginalChartExpectation n a (fun x => ∑ i, h (x i)) =
      ∫ x : ℝ × ℝ, h x * edgePhysicalK n a x x ∂bulkHalfPlane := by
  unfold edgeOriginalChartExpectation
  change bulkOriginalChartExpectation n (Real.sqrt 2) a (fun x => ∑ i, (h ∘ edgeChartEquiv n) (x i)) = _
  rw [bulkOriginalChart_expected_count n _ a _ (hm.comp (edgeChartEquiv n).measurable) (fun _ => hb _)]
  let E := edgeChartEquiv n
  let F (x : ℝ × ℝ) : ℂ := h x * bulkPhysicalK n (Real.sqrt 2) a (E.symm x) (E.symm x)
  have hF (x : ℝ × ℝ) : (h ∘ E) x * bulkPhysicalK n (Real.sqrt 2) a x x = F (E x) := by
    unfold F
    rw [E.symm_apply_apply]
    rfl
  change (∫ x, (h ∘ E) x * bulkPhysicalK n (Real.sqrt 2) a x x ∂bulkHalfPlane) = _
  simp_rw [hF]
  rw [← integral_map_equiv E,show Measure.map E bulkHalfPlane = _ from edgeChart_map n, integral_smul_measure,
    ENNReal.toReal_ofReal (edgeScale_pos n).le, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold F edgePhysicalK bulkPhysicalK
  rw [edgeKernel_actual_scaled n a _ _ _ _ ha,Complex.real_smul]
  change _ * (h x * bulkKernelFinite n (Real.sqrt 2) a x.1 (edgeScale n*x.2) x.1 (edgeScale n*x.2)) =
    h x * (_ * _)
  ring

#print axioms edgeOriginalChart_expected_count
end
end GinibreWall
