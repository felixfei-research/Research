import GinibreEdgeKernelFinite

open NormedSpace MeasureTheory Filter Set Matrix
open scoped ENNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1400000

def edgeChartEquiv (n : ℕ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun x := (x.1,(edgeScale n)⁻¹ * x.2)
  invFun x := (x.1,edgeScale n * x.2)
  left_inv x := by
    ext <;> simp [← mul_assoc,mul_inv_cancel₀ (edgeScale_pos n).ne']
  right_inv x := by
    ext <;> simp [← mul_assoc,inv_mul_cancel₀ (edgeScale_pos n).ne']
  measurable_toFun := by
    change Measurable (fun x : ℝ × ℝ => (x.1,(edgeScale n)⁻¹ * x.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : ℝ × ℝ => (x.1,edgeScale n * x.2))
    fun_prop

def edgeChartProductEquiv (n k : ℕ) : (Fin k → ℝ × ℝ) ≃ᵐ (Fin k → ℝ × ℝ) :=
  MeasurableEquiv.piCongrRight (fun _ => edgeChartEquiv n)

theorem edgeChart_map (n : ℕ) :
    Measure.map (edgeChartEquiv n) bulkHalfPlane = ENNReal.ofReal (edgeScale n) • bulkHalfPlane := by
  unfold bulkHalfPlane
  change Measure.map (Prod.map id (fun y : ℝ => (edgeScale n)⁻¹ * y))
    ((volume.restrict (Ioi 0)).prod volume) = _
  rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),Measure.map_id]
  have h : Measure.map (fun y : ℝ => (edgeScale n)⁻¹ * y) volume =
      ENNReal.ofReal (edgeScale n) • volume := by
    simp_rw [mul_comm ((edgeScale n)⁻¹)]
    rw [Real.map_volume_mul_right (inv_ne_zero (edgeScale_pos n).ne'),inv_inv,
      abs_of_pos (edgeScale_pos n)]
  rw [h,Measure.prod_smul_right]

theorem edgeChart_map_product (n k : ℕ) :
    Measure.map (edgeChartProductEquiv n k) (bulkPhysicalMu k) =
      (ENNReal.ofReal (edgeScale n))^k • bulkPhysicalMu k := by
  let E := edgeChartEquiv n
  let c := ENNReal.ofReal (edgeScale n)
  have hE : Measure.map E bulkHalfPlane = c • bulkHalfPlane := edgeChart_map n
  letI : SigmaFinite (c • bulkHalfPlane) := by
    change SigmaFinite (Real.toNNReal (edgeScale n) • bulkHalfPlane)
    infer_instance
  letI : SigmaFinite (Measure.map E bulkHalfPlane) := by rw [hE]; infer_instance
  change Measure.map (fun (x : Fin k → ℝ × ℝ) i => E (x i)) (Measure.pi (fun _ => bulkHalfPlane)) =
    c^k • Measure.pi (fun _ : Fin k => bulkHalfPlane)
  rw [Measure.pi_map_pi (fun _ => E.measurable.aemeasurable)]
  simp_rw [hE]
  refine Measure.pi_eq (μ := fun _ : Fin k => c • bulkHalfPlane) (fun s hs => ?_)
  rw [Measure.smul_apply,Measure.pi_pi]
  change c ^ k * (∏ i, bulkHalfPlane (s i)) = ∏ i, c * bulkHalfPlane (s i)
  rw [Finset.prod_mul_distrib]
  simp

theorem edge_chart_real_height (n : ℕ) (a : ℝ) (x : ℝ × ℝ) :
    bulkPhysicalPoint n (Real.sqrt 2) a ((edgeChartEquiv n).symm x) =
      ((a+x.1/(bulkN n) : ℝ):ℂ) + (edgeY n x.2 : ℂ)*Complex.I := by
  unfold bulkPhysicalPoint
  change _ + (bulkChart (bulkN n) (Real.sqrt 2) (edgeScale n*x.2) : ℂ)*Complex.I = _
  rw [bulkChart_eq_edgeY]
  rfl

def edgePhysicalK (n : ℕ) (a : ℝ) (x y : ℝ × ℝ) : ℂ := edgeKernelFinite n a x.1 x.2 y.1 y.2

def edgeOfficialLaplace (n : ℕ) (a : ℝ) (h : ℝ × ℝ → ℂ) : ℂ :=
  bulkOfficialConditionedLaPlace n (Real.sqrt 2) a (h ∘ edgeChartEquiv n)

theorem edge_actual_Fredholm_finite (n : ℕ) (a : ℝ) (ha : Real.sqrt 2 < a)
    (h : ℝ × ℝ → ℂ) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1) :
    edgeOfficialLaplace n a h = bulkFredholmSeries bulkHalfPlane h (edgePhysicalK n a) := by
  unfold edgeOfficialLaplace
  rw [← bulk_actual_conditioned_chart_identity,bulk_finite_Laplace_is_conditional_chart,
    bulk_actual_finite_Laplace_series _ _ _ _ (hm.comp (edgeChartEquiv n).measurable) (fun _ => hb _)]
  unfold bulkFredholmSeries
  congr 1
  funext k
  unfold bulkFredholmTerm bulkPlainWeightedMoment
  congr 1
  let M := edgeChartProductEquiv n k
  let F : (Fin k → ℝ × ℝ) → ℂ := fun x => (∏ i, h (x i)) *
    bulkCorrDet (bulkPhysicalK n (Real.sqrt 2) a) k (M.symm x)
  have hF (x : Fin k → ℝ × ℝ) : (∏ i, ((h ∘ edgeChartEquiv n) (x i))) *
      bulkCorrDet (bulkPhysicalK n (Real.sqrt 2) a) k x = F (M x) := by
    unfold F
    rw [M.symm_apply_apply]
    rfl
  simp_rw [hF]
  rw [← integral_map_equiv M,edgeChart_map_product,integral_smul_measure]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (edgeScale_pos n).le]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold F
  have hk : bulkCorrDet (edgePhysicalK n a) k x =
      ((edgeScale n : ℝ):ℂ)^k * bulkCorrDet (bulkPhysicalK n (Real.sqrt 2) a) k (M.symm x) := by
    unfold bulkCorrDet edgePhysicalK bulkPhysicalK
    simp_rw [edgeKernel_actual_scaled n a _ _ _ _ ha]
    change (((edgeScale n : ℝ):ℂ) • (Matrix.of (fun i j : Fin k =>
      bulkKernelFinite n (Real.sqrt 2) a (M.symm x i).1 (M.symm x i).2
        (M.symm x j).1 (M.symm x j).2))).det = _
    rw [Matrix.det_smul,Fintype.card_fin]
  change _ = (∏ i,h (x i))*bulkCorrDet (edgePhysicalK n a) k x
  rw [hk,Complex.real_smul,Complex.ofReal_pow]
  ring

#print axioms edge_actual_Fredholm_finite
end
end GinibreWall
