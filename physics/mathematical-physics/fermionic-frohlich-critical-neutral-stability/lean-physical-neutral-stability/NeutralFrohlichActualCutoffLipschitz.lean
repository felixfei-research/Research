import NeutralFrohlichActualCutoffSecondDerivative

/-! Explicit global Lipschitz bounds for the fixed cutoff and its
first derivative, including the two piecewise-polynomial seams. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace NeutralFrohlichGram

lemma cutoff_bump_on_closed (t:ℝ) (ha:cutoffA≤t) (hb:t≤cutoffB):
    cutoffBump t=(t-cutoffA)*(cutoffB-t):=
  max_eq_right (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))

lemma cutoff_bump_inside_lipschitz {x y:ℝ} (hx:cutoffA≤x ∧ x≤cutoffB)
    (hy:cutoffA≤y ∧ y≤cutoffB):
    |cutoffBump x-cutoffBump y|≤|x-y| := by
  rw [cutoff_bump_on_closed _ hx.1 hx.2,cutoff_bump_on_closed _ hy.1 hy.2]
  have h:((x-cutoffA)*(cutoffB-x)-(y-cutoffA)*(cutoffB-y))=
    (x-y)*(cutoffA+cutoffB-x-y):=by ring
  rw [h,abs_mul]
  have hx1:=hx.1;have hx2:=hx.2;have hy1:=hy.1;have hy2:=hy.2
  have hC:|cutoffA+cutoffB-x-y|≤1:=by
    unfold cutoffA cutoffB at *
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact mul_le_of_le_one_right (abs_nonneg _) hC

theorem actual_cutoff_bump_lipschitz (x y:ℝ):
    |cutoffBump x-cutoffBump y|≤|x-y| := by
  wlog hxy:x≤y generalizing x y
  · simpa only [abs_sub_comm] using this y x (le_of_not_ge hxy)
  by_cases hæ:x<cutoffA
  · rw [cutoff_bump_before x hæ.le]
    by_cases hy:y≤cutoffA
    · simp [cutoff_bump_before y hy]
    by_cases hy2:cutoffB≤y
    · simp [cutoff_bump_after y hy2]
    have hyA:cutoffA≤y:=le_of_lt (lt_of_not_ge hy)
    have hyB:y≤cutoffB:=le_of_lt (lt_of_not_ge hy2)
    have h:=cutoff_bump_inside_lipschitz ⟨le_rfl,cutoffA_lt_B.le⟩ ⟨hyA,hyB⟩
    rw [cutoff_bump_before cutoffA le_rfl] at h
    exact h.trans (by rw [abs_of_nonpos (sub_nonpos.mpr hyA),abs_of_nonpos (sub_nonpos.mpr hxy)];linarith)
  by_cases hx:cutoffB≤x
  · rw [cutoff_bump_after x hx,cutoff_bump_after y (hx.trans hxy),sub_self,abs_zero]
    exact abs_nonneg _
  have hxA:cutoffA≤x:=le_of_not_gt hæ
  have hxB:x≤cutoffB:=le_of_lt (lt_of_not_ge hx)
  by_cases hy:cutoffB≤y
  · rw [cutoff_bump_after y hy]
    have h:=cutoff_bump_inside_lipschitz ⟨hxA,hxB⟩ ⟨cutoffA_lt_B.le,le_rfl⟩
    rw [cutoff_bump_after cutoffB le_rfl] at h
    exact h.trans (by rw [abs_of_nonpos (sub_nonpos.mpr hxB),abs_of_nonpos (sub_nonpos.mpr hxy)];linarith)
  · exact cutoff_bump_inside_lipschitz ⟨hxA,hxB⟩ ⟨hxA.trans hxy,le_of_lt (lt_of_not_ge hy)⟩

theorem actual_cutoff_deriv_lipschitz (x y:ℝ):
    |deriv actualUnitCutoff x-deriv actualUnitCutoff y|≤cutoffMass⁻¹*|x-y| := by
  rw [(actual_unit_cutoff_bump_derivative x).deriv,(actual_unit_cutoff_bump_derivative y).deriv]
  rw [←sub_div,show -cutoffBump x- -cutoffBump y=-(cutoffBump x-cutoffBump y) by ring,abs_div,abs_neg,abs_of_nonneg cutoff_mass_pos.le]
  exact (div_le_div_of_nonneg_right (actual_cutoff_bump_lipschitz x y) cutoff_mass_pos.le).trans_eq (by ring)

theorem actual_cutoff_lipschitz (x y:ℝ):
    |actualUnitCutoff x-actualUnitCutoff y|≤cutoffMass⁻¹*|x-y| := by
  exact (show ‖actualUnitCutoff x-actualUnitCutoff y‖≤cutoffMass⁻¹*‖x-y‖ from
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _=>actual_unit_cutoff_contDiff.differentiable le_rfl t)
      (fun t _=>by simpa [Real.norm_eq_abs] using actual_unit_cutoff_deriv_bounded t)
      (mem_univ y) (mem_univ x)) |>.trans_eq (by simp [Real.norm_eq_abs])

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_cutoff_bump_lipschitz
#print axioms NeutralFrohlichGram.actual_cutoff_deriv_lipschitz
#print axioms NeutralFrohlichGram.actual_cutoff_lipschitz
