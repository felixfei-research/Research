import RobinCrossCutBoxRegion
import RobinSmoothThin
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinSmoothing
set_option maxHeartbeats 900000
abbrev CrossFace (k : ℕ) := (Fin (k+2)×Bool) ⊕ (Bool×Bool)
def crossFaceVector (k : ℕ) : CrossFace k→Point (k+2)
  | .inl (i,s) => sign s•EuclideanSpace.single i (1:ℝ)
  | .inr (s,t) => sign s•(EuclideanSpace.single 0 (1:ℝ)+sign t•EuclideanSpace.single 1 (1:ℝ))
def crossWallL (k : ℕ) (j : CrossFace k) : Point (k+2)→L[ℝ]ℝ := innerSL ℝ (crossFaceVector k j)
def crossWallB (k : ℕ) (s a : ℝ) : CrossFace k→ℝ
  | .inl _ => s
  | .inr _ => 2*s-a
theorem sign_abs_one (s : Bool) : |sign s|=1 := by cases s <;> norm_num [sign]
theorem cross_wall_norm_coord (k : ℕ) (i : Fin (k+2)) (s : Bool) :
    ‖crossWallL k (.inl (i,s))‖=1 := by
  rw [crossWallL,innerSL_apply_norm,crossFaceVector,norm_smul,Real.norm_eq_abs,sign_abs_one,EuclideanSpace.norm_single]
  norm_num
theorem cross_wall_norm_diag (k : ℕ) (s t : Bool) :
    ‖crossWallL k (.inr (s,t))‖=Real.sqrt 2 := by
  rw [crossWallL,innerSL_apply_norm,crossFaceVector,norm_smul,Real.norm_eq_abs,sign_abs_one,one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num),norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,sign_abs_one,one_mul,
    EuclideanSpace.norm_single,EuclideanSpace.norm_single]
  have H : ⟪EuclideanSpace.single (0:Fin (k+2)) (1:ℝ),EuclideanSpace.single 1 (1:ℝ)⟫_ℝ=0 := by
    rw [←EuclideanSpace.basisFun_apply,←EuclideanSpace.basisFun_apply]
    exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (k+2)) ℝ).orthonormal _ _).trans (if_neg (Fin.zero_ne_one))
  rw [H]
  norm_num
theorem cross_wall_coord (k : ℕ) (i : Fin (k+2)) (s : Bool) (z : Point (k+2)) :
    crossWallL k (.inl (i,s)) z=sign s*z i := by
  change ⟪sign s•EuclideanSpace.single i (1:ℝ),z⟫_ℝ=_
  rw [real_inner_smul_left,EuclideanSpace.inner_single_left]
  simp
theorem cross_wall_diag (k : ℕ) (s t : Bool) (z : Point (k+2)) :
    crossWallL k (.inr (s,t)) z=sign s*(z 0+sign t*z 1) := by
  change ⟪sign s•(EuclideanSpace.single 0 (1:ℝ)+sign t•EuclideanSpace.single 1 (1:ℝ)),z⟫_ℝ=_
  rw [real_inner_smul_left,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left]
  simp
theorem cross_cut_box_wall_eq (k : ℕ) (s a : ℝ) :
    crossCutBox k s a={z | ∀ j,crossWallL k j z<crossWallB k s a j} := by
  ext z
  change ((∀ i : Fin (k+2),|z i|<s) ∧ |z 0+z 1|<2*s-a ∧ |z 0-z 1|<2*s-a)↔
    ∀ j : CrossFace k,crossWallL k j z<crossWallB k s a j
  constructor
  · rintro ⟨h1,h2,h3⟩ j
    rcases j with ⟨i,t⟩|⟨t,r⟩
    · rw [cross_wall_coord]
      exact (all_sign_lt_iff (z i) s).2 (h1 i) t
    · rw [cross_wall_diag]
      cases r
      · simpa only [sign,Bool.false_eq_true,ite_false,neg_one_mul,sub_eq_add_neg] using (all_sign_lt_iff (z 0-z 1) (2*s-a)).2 h3 t
      · simpa [sign] using (all_sign_lt_iff (z 0+z 1) (2*s-a)).2 h2 t
  · intro H
    refine ⟨?_,?_,?_⟩
    · intro i
      apply (all_sign_lt_iff (z i) s).1
      intro t
      have h:=H (.inl (i,t))
      rw [cross_wall_coord] at h
      exact h
    · apply (all_sign_lt_iff (z 0+z 1) (2*s-a)).1
      intro t
      have h:=H (.inr (t,true))
      rw [cross_wall_diag] at h
      simpa [sign] using h
    · apply (all_sign_lt_iff (z 0-z 1) (2*s-a)).1
      intro t
      have h:=H (.inr (t,false))
      rw [cross_wall_diag] at h
      simpa only [sign,Bool.false_eq_true,ite_false,neg_one_mul,sub_eq_add_neg] using h

#print axioms cross_wall_norm_coord
#print axioms cross_wall_norm_diag
#print axioms cross_wall_coord
#print axioms cross_wall_diag
#print axioms cross_cut_box_wall_eq
end RobinFull
