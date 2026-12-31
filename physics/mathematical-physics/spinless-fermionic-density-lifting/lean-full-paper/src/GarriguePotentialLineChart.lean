import GarriguePhysicalPairForm

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "E" => (Fin 1→ℝ)

theorem smoothPotentialBound_fin_one (w:E→ℝ≥0∞) (hw:Measurable w)
    (hm:(∫⁻ x,w x)≠⊤) :
    ∃ C:ℝ≥0∞, C ≠ ⊤ ∧ SmoothPotentialBound (H:=H) volume w C := by
  let T : E ≃L[ℝ] ℝ := ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1=>ℝ)
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1=>ℝ)
  have hT : MeasurePreserving T volume volume := volume_preserving_piUnique _
  have hS : MeasurePreserving T.symm volume volume := hT.symm e
  let w' := w ∘ T.symm
  have hwm : (∫⁻ y,w' y)≠⊤ := by
    rw [show (∫⁻ y,w' y) = ∫⁻ x,w x from hS.lintegral_comp_emb T.symm.toHomeomorph.measurableEmbedding w]
    exact hm
  obtain ⟨C,hC,hB⟩ := potential_bound_line (H:=H) w' (hw.comp T.symm.continuous.measurable).aemeasurable hwm
  let L : ℝ≥0∞ := ‖T.symm.toContinuousLinearMap‖ₑ^(2:ℝ)
  let M := max 1 L
  have hL : L≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top
  have hM : M≠⊤ := by rcases le_total 1 L with h|h <;> simp [M,max_eq_right h,max_eq_left h,hL]
  refine ⟨C*M,ENNReal.mul_ne_top hC hM,?_⟩
  intro u hu hc
  let v := u ∘ T.symm
  have hv : ContDiff ℝ 1 v := hu.comp T.symm.contDiff
  have hvc : HasCompactSupport v := hc.comp_isClosedEmbedding T.symm.toHomeomorph.isClosedEmbedding
  have h := hB v hv hvc
  have h1 : (∫⁻ x,w x*‖u x‖ₑ^(2:ℝ))=∫⁻ y,w' y*‖v y‖ₑ^(2:ℝ) := by
    symm
    exact hS.lintegral_comp_emb T.symm.toHomeomorph.measurableEmbedding (fun x:E=>w x*‖u x‖ₑ^(2:ℝ))
  have h2 : (∫⁻ y,‖v y‖ₑ^(2:ℝ))=∫⁻ x,‖u x‖ₑ^(2:ℝ) :=
    hS.lintegral_comp_emb T.symm.toHomeomorph.measurableEmbedding (fun x:E=>‖u x‖ₑ^(2:ℝ))
  have hd y : fderiv ℝ v y = (fderiv ℝ u (T.symm y)).comp T.symm.toContinuousLinearMap := by
    unfold v; rw [fderiv_comp y (hu.differentiable le_rfl).differentiableAt T.symm.differentiableAt,T.symm.fderiv]
  have hdb y : ‖fderiv ℝ v y‖ₑ^(2:ℝ) ≤ L*‖fderiv ℝ u (T.symm y)‖ₑ^(2:ℝ) := by
    rw [hd y]
    have h := ENNReal.rpow_le_rpow (ContinuousLinearMap.opENorm_comp_le (fderiv ℝ u (T.symm y)) T.symm.toContinuousLinearMap) (by norm_num:0≤(2:ℝ))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),mul_comm] at h
    exact h
  have h3 : (∫⁻ y,‖fderiv ℝ v y‖ₑ^(2:ℝ)) ≤ L*(∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ)) := by
    refine (lintegral_mono hdb).trans_eq ?_
    rw [← hS.lintegral_comp_emb T.symm.toHomeomorph.measurableEmbedding (fun x:E=>‖fderiv ℝ u x‖ₑ^(2:ℝ))]
    exact lintegral_const_mul'' _ (((hu.continuous_fderiv (by norm_num)).comp T.symm.continuous).enorm.measurable.pow_const _).aemeasurable
  rw [h1]
  refine h.trans ?_
  rw [h2]
  calc
    _ ≤ C*((∫⁻ x,‖u x‖ₑ^(2:ℝ))+L*(∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ))) :=
      mul_le_mul_left' (add_le_add_left h3 _) _
    _ ≤ C*(M*(∫⁻ x,‖u x‖ₑ^(2:ℝ))+M*(∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ))) := by
      gcongr
      · exact le_of_eq_of_le (one_mul _).symm (mul_le_mul_right' (le_max_left 1 L) _)
      · exact le_max_right _ _
    _ = _ := by ring

#print axioms smoothPotentialBound_fin_one
end GarrigueFull
