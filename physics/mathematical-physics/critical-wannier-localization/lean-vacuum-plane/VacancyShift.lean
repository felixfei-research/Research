import VacancyStack
noncomputable section
open scoped ENNReal InnerProductSpace
namespace WannierVacuum
open Classical
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def pull (σ : Equiv.Perm ℤ) (v : Layers H) : Layers H :=
  ⟨fun j=>v (σ j), by
    apply (memℓp_gen_iff (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal)).2
    have h := (lp.memℓp v).summable (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal)
    exact σ.summable_iff.mpr h⟩

theorem pull_apply (σ : Equiv.Perm ℤ) (v : Layers H) (j : ℤ) : pull σ v j=v (σ j) := rfl

theorem norm_pull (σ : Equiv.Perm ℤ) (v : Layers H) : ‖pull σ v‖=‖v‖ := by
  have h (w : Layers H) : ‖w‖^2=(∑' j,‖w j‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal) w
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h,h]
  exact σ.tsum_eq (fun j : ℤ=>‖v j‖^2)

def pullIso (σ : Equiv.Perm ℤ) : Layers H ≃ₗᵢ[ℂ] Layers H :=
  { toLinearEquiv :=
      { toFun := pull σ
        invFun := pull σ.symm
        left_inv := by intro v; ext j; simp only [pull_apply,Equiv.apply_symm_apply]
        right_inv := by intro v; ext j; simp only [pull_apply,Equiv.symm_apply_apply]
        map_add' := by intro x y; ext j; rfl
        map_smul' := by intro c x; ext j; rfl }
    norm_map' := norm_pull σ }

def oneLayerShift : Equiv.Perm ℤ where
  toFun j := j-1
  invFun j := j+1
  left_inv j := by dsimp; omega
  right_inv j := by dsimp; omega

def shiftUp : Layers H ≃ₗᵢ[ℂ] Layers H := pullIso oneLayerShift

theorem shiftUp_apply (v : Layers H) (j : ℤ) : shiftUp v j=v (j-1) := rfl
theorem shiftUp_symm_apply (v : Layers H) (j : ℤ) : shiftUp.symm v j=v (j+1) := rfl

theorem shiftStack_eq_positive (P : H→L[ℂ] H) (hP : ‖P‖≤1) (v : Layers H) :
    shiftUp (stackOp P hP (Set.Ici 0) (shiftUp.symm v)) = stackOp P hP (Set.Ioi 0) v := by
  ext j
  rw [shiftUp_apply,stackOp_apply,stackOp_apply]
  have h : j-1∈Set.Ici (0:ℤ) ↔ j∈Set.Ioi (0:ℤ) := by simp only [Set.mem_Ici,Set.mem_Ioi]; omega
  rw [h,shiftUp_symm_apply,sub_add_cancel]

theorem actual_stack_shift_split (P : H→L[ℂ] H) (hP : ‖P‖≤1) (v : Layers H) :
    stackOp P hP (Set.Ici 0) v =
      stackOp P hP {0} v + shiftUp (stackOp P hP (Set.Ici 0) (shiftUp.symm v)) := by
  rw [shiftStack_eq_positive,stack_nonnegative_split,ContinuousLinearMap.add_apply]

theorem actual_stack_shift_orthogonal (P : H→L[ℂ] H) (hP : ‖P‖≤1) (v : Layers H) :
    stackOp P hP {0} (shiftUp (stackOp P hP (Set.Ici 0) (shiftUp.symm v))) = 0 := by
  rw [shiftStack_eq_positive]
  ext j
  simp only [stackOp_apply,Set.mem_singleton_iff,Set.mem_Ioi]
  by_cases h : j=0
  · subst j; simp
  · simp [h]

end WannierVacuum
