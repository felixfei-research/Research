import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic
noncomputable section
open scoped ENNReal
namespace WannierVacuum
open Classical
abbrev Layers (H : Type*) [NormedAddCommGroup H] := lp (fun _ : ℤ=>H) 2
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def stack (P : H→L[ℂ] H) (hP : ‖P‖≤1) (S : Set ℤ) (v : Layers H) : Layers H :=
  ⟨fun j=>if j∈S then P (v j) else 0, by
    classical
    apply memℓp_gen_iff (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal) |>.2
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    have hv : Summable (fun j=>‖v j‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
        ((lp.memℓp v).summable (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal))
    apply Summable.of_nonneg_of_le (fun j=>sq_nonneg _) _ hv
    intro j
    split_ifs with hj
    · have h := (P.le_opNorm (v j)).trans (by simpa using mul_le_mul_of_nonneg_right hP (norm_nonneg (v j)))
      gcongr
    · simp⟩

theorem stack_apply (P : H→L[ℂ] H) (hP : ‖P‖≤1) (S : Set ℤ) (v : Layers H) (j : ℤ) :
    stack P hP S v j = if j∈S then P (v j) else 0 := rfl


theorem norm_stack_le (P : H→L[ℂ] H) (hP : ‖P‖≤1) (S : Set ℤ) (v : Layers H) :
    ‖stack P hP S v‖≤‖v‖ := by
  apply lp.norm_le_of_tsum_le (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal) (norm_nonneg _)
  rw [lp.norm_rpow_eq_tsum (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal) v]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  apply Summable.tsum_le_tsum
  · intro j
    rw [stack_apply]
    split_ifs with hj
    · have h := (P.le_opNorm (v j)).trans (by simpa using mul_le_mul_of_nonneg_right hP (norm_nonneg (v j)))
      gcongr
    · simp
  · simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      ((lp.memℓp (stack P hP S v)).summable (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal))
  · simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      ((lp.memℓp v).summable (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal))

def stackOp (P : H→L[ℂ] H) (hP : ‖P‖≤1) (S : Set ℤ) : Layers H→L[ℂ] Layers H :=
  LinearMap.mkContinuous
    { toFun := stack P hP S
      map_add' := by
        intro x y
        ext j
        simp only [stack_apply,lp.coeFn_add,Pi.add_apply]
        split_ifs <;> simp
      map_smul' := by
        intro c x
        ext j
        simp only [stack_apply,lp.coeFn_smul,Pi.smul_apply,RingHom.id_apply]
        split_ifs <;> simp }
    1 (by intro v; simp only [LinearMap.coe_mk,AddHom.coe_mk,one_mul]; exact norm_stack_le P hP S v)

theorem stackOp_apply (P : H→L[ℂ] H) (hP : ‖P‖≤1) (S : Set ℤ) (v : Layers H) (j : ℤ) :
    stackOp P hP S v j = if j∈S then P (v j) else 0 := rfl

theorem stack_idempotent (P : H→L[ℂ] H) (hP : ‖P‖≤1)
    (hI : ∀ x,P (P x)=P x) (S : Set ℤ) (v : Layers H) :
    stackOp P hP S (stackOp P hP S v)=stackOp P hP S v := by
  ext j
  simp only [stackOp_apply]
  split_ifs <;> simp [hI]

theorem stack_nonnegative_split (P : H→L[ℂ] H) (hP : ‖P‖≤1) :
    stackOp P hP (Set.Ici 0) = stackOp P hP {0} + stackOp P hP (Set.Ioi 0) := by
  apply ContinuousLinearMap.ext
  intro v
  ext j
  simp only [ContinuousLinearMap.add_apply,lp.coeFn_add,Pi.add_apply,stackOp_apply,Set.mem_Ici,
    Set.mem_Ioi,Set.mem_singleton_iff]
  rcases lt_trichotomy j 0 with h|h|h
  · simp [h.ne,not_le.mpr h,not_lt.mpr h.le]
  · subst j; simp
  · simp [h,h.le,h.ne']
end WannierVacuum
