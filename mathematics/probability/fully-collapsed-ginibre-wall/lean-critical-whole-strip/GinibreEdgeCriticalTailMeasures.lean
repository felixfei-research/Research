import GinibreEdgeCriticalTailDiagonal

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2800000

def edgeCriticalNormal : Measure ℝ :=
  volume.withDensity (fun u => ENNReal.ofReal (edgeCriticalTailC*Real.exp (-2*Real.sqrt 2*u)))

def edgeCriticalGaussian (n : ℕ) : Measure ℝ :=
  volume.withDensity (fun u =>
    ENNReal.ofReal ((edgeCriticalTailC/(Real.sqrt 2)^2)*Real.exp (-u^2/bulkN n)))

def edgeCriticalErrorMeasure (n : ℕ) : Measure ℝ :=
  volume.withDensity (fun v => ENNReal.ofReal (edgeCriticalErrorDiag n v))

lemma edgeCriticalTailC_pos : 0 < edgeCriticalTailC :=
  mul_pos (by norm_num) (inv_pos.mpr (Real.exp_pos _))

theorem edgeCritical_diag_rectangle (n : ℕ) (U V : Set ℝ) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (hu : U ⊆ Ici 0) :
    edgeDiagMeasure n (Real.sqrt 2) (U ×ˢ V) ≤
      edgeCriticalNormal U * edgeUnmarkedDiagMeasure n V +
        edgeCriticalGaussian n U * edgeCriticalErrorMeasure n V := by
  unfold edgeDiagMeasure edgeCriticalNormal edgeUnmarkedDiagMeasure
    edgeCriticalGaussian edgeCriticalErrorMeasure
  rw [withDensity_apply _ (hU.prod hV),withDensity_apply _ hU,withDensity_apply _ hV,
    withDensity_apply _ hU,withDensity_apply _ hV]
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
  let f (u : ℝ) := ENNReal.ofReal (edgeCriticalTailC*Real.exp (-2*Real.sqrt 2*u))
  let g (v : ℝ) := ENNReal.ofReal ((edgeProjectionKernel n v v).re)
  let F (u : ℝ) := ENNReal.ofReal ((edgeCriticalTailC/(Real.sqrt 2)^2)*Real.exp (-u^2/bulkN n))
  let G (v : ℝ) := ENNReal.ofReal (edgeCriticalErrorDiag n v)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by
    unfold g
    simp_rw [edgeRawEval_diag]
    exact ((edgeRawEval_continuous n).norm.pow 2).measurable.ennreal_ofReal
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by
    unfold G edgeCriticalErrorDiag
    exact (((edgeRaise n).continuous.comp (edgeRawEval_continuous n)).sub
      ((edgeRawEval_continuous n).const_smul (Real.sqrt 2))).norm.pow 2 |>.measurable.ennreal_ofReal
  let μ := (volume : Measure ℝ).restrict U
  let ν := (volume : Measure ℝ).restrict V
  change (∫⁻ z, ENNReal.ofReal (edgePhysicalK n (Real.sqrt 2) z z).re ∂μ.prod ν) ≤
      (∫⁻ u, f u ∂μ)*(∫⁻ v, g v ∂ν)+(∫⁻ u, F u ∂μ)*(∫⁻ v,G v ∂ν)
  rw [←lintegral_prod_mul hf.aemeasurable hg.aemeasurable,
    ←lintegral_prod_mul hF.aemeasurable hG.aemeasurable]
  have hp : Measurable (fun z : ℝ × ℝ => f z.1*g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [←lintegral_add_left hp]
  apply lintegral_mono_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ)
    (ν := ν)).ae (ae_restrict_mem hU)] with z hz
  change ENNReal.ofReal (edgeKernelFinite n (Real.sqrt 2) z.1 z.2 z.1 z.2).re ≤
    f z.1*g z.2+F z.1*G z.2
  have hc := edgeCriticalTailC_pos
  unfold f g F G
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ edgeCriticalTailC*Real.exp _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (edgeCriticalTailC/(Real.sqrt 2)^2)*Real.exp _),
    ← ENNReal.ofReal_add (by rw [edgeRawEval_diag]; positivity) (by unfold edgeCriticalErrorDiag; positivity)]
  exact ENNReal.ofReal_le_ofReal (edgeKernel_diag_critical n z.1 z.2 (hu hz))

lemma edgeCritical_gaussian_mass (n : ℕ) :
    edgeCriticalGaussian n (Ici 0) =
      ENNReal.ofReal ((edgeCriticalTailC/(Real.sqrt 2)^2)*(Real.sqrt (Real.pi/(1/bulkN n))/2)) := by
  let c := edgeCriticalTailC/(Real.sqrt 2)^2
  have hc := edgeCriticalTailC_pos
  unfold edgeCriticalGaussian
  rw [withDensity_apply _ measurableSet_Ici,
    Measure.restrict_congr_set (Ioi_ae_eq_Ici.symm : (Ici (0:ℝ) : Set ℝ) =ᵐ[volume] Ioi 0)]
  have h (u : ℝ) : -u^2/bulkN n = -(1/bulkN n)*u^2 := by ring
  simp_rw [h]
  have hin : Integrable (fun u : ℝ => c*Real.exp (-(1/(bulkN n))*u^2)) :=
    (integrable_exp_neg_mul_sq (b := 1/(bulkN n)) (one_div_pos.mpr (bulkN_pos n))).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hin.integrableOn (Eventually.of_forall (by intro; positivity)),
    integral_const_mul,integral_gaussian_Ioi]

lemma edgeCritical_normal_tail (U : ℝ) :
    edgeCriticalNormal (Ioi U) =
      ENNReal.ofReal (edgeCriticalTailC*(2*Real.sqrt 2)⁻¹*Real.exp (-2*Real.sqrt 2*U)) := by
  have hc := edgeCriticalTailC_pos
  let a := Real.sqrt 2
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  unfold edgeCriticalNormal
  rw [withDensity_apply _ measurableSet_Ioi,← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (a := -2*a) (by linarith) U).const_mul _)
      (Eventually.of_forall (by intro; positivity)),
    integral_const_mul,integral_exp_mul_Ioi (a := -2*a) (by linarith) U]
  congr 1
  unfold a
  rw [show (-2:ℝ)*Real.sqrt 2 = -(2*Real.sqrt 2) by ring,div_neg,neg_div,neg_neg]
  ring

lemma edgeCritical_normal_mass :
    edgeCriticalNormal (Ici 0) = ENNReal.ofReal (edgeCriticalTailC*(2*Real.sqrt 2)⁻¹) := by
  have h : edgeCriticalNormal (Ici 0) = edgeCriticalNormal (Ioi 0) := by
    unfold edgeCriticalNormal
    rw [withDensity_apply _ measurableSet_Ici,withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_congr_set (Ioi_ae_eq_Ici.symm : (Ici (0:ℝ) : Set ℝ) =ᵐ[volume] Ioi 0)]
  rw [h,edgeCritical_normal_tail]
  simp

#print axioms edgeCritical_diag_rectangle
end
end GinibreWall
