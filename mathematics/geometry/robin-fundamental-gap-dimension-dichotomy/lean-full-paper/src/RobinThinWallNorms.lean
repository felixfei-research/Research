import RobinThinExpansionSlice
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinSmoothing
set_option maxHeartbeats 900000
def thinWallVector (k : ℕ) (D ε : ℝ) : RobinSmoothing.Face k→Point (k+3)
  | .inl s => sign s•EuclideanSpace.single 0 (1:ℝ)
  | .inr (.inl (j,s)) => sign s•EuclideanSpace.single j.succ (1:ℝ)
  | .inr (.inr (s,t,r)) =>
      sign s•(EuclideanSpace.single (0:Fin (k+2)).succ (1:ℝ)+sign t•EuclideanSpace.single (1:Fin (k+2)).succ (1:ℝ))+
        (ε/(5*D)*sign r)•EuclideanSpace.single 0 (1:ℝ)
theorem thin_wall_inner (k : ℕ) (D ε : ℝ) (j : RobinSmoothing.Face k) :
    thinPhysicalWall k D ε j=innerSL ℝ (thinWallVector k D ε j) := by
  ext z
  have h1 : (thinCoordinates k z).1=z 0 := rfl
  have h2 (i : Fin (k+2)) : (thinCoordinates k z).2 i=z i.succ := by
    change z ((0:Fin (k+3)).succAbove i)=_
    rw [Fin.succAbove_zero]
  change thinWallLinear k D ε j (thinCoordinates k z)=⟪thinWallVector k D ε j,z⟫_ℝ
  rcases j with s|j
  · simp [thinWallLinear,thinWallVector,h1,real_inner_smul_left,EuclideanSpace.inner_single_left]
  · rcases j with ⟨i,s⟩|⟨s,t,r⟩
    · simp [thinWallLinear,thinWallVector,h2,real_inner_smul_left,EuclideanSpace.inner_single_left]
    · simp [thinWallLinear,thinWallVector,h1,h2,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]

theorem thin_wall_norm_coord (k : ℕ) (D ε : ℝ) (i : Fin (k+2)) (s : Bool) :
    ‖thinPhysicalWall k D ε (.inr (.inl (i,s)))‖=1 := by
  rw [thin_wall_inner,innerSL_apply_norm,thinWallVector,norm_smul,Real.norm_eq_abs,sign_abs_one,EuclideanSpace.norm_single]
  norm_num
theorem thin_wall_norm_diag (k : ℕ) (D ε : ℝ) (s t r : Bool) :
    ‖thinPhysicalWall k D ε (.inr (.inr (s,t,r)))‖=Real.sqrt (2+(ε/(5*D))^2) := by
  rw [thin_wall_inner,innerSL_apply_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),thinWallVector,norm_add_sq_real,
    norm_smul,Real.norm_eq_abs,sign_abs_one,one_mul,norm_add_sq_real,
    norm_smul,Real.norm_eq_abs,sign_abs_one,one_mul,EuclideanSpace.norm_single,EuclideanSpace.norm_single,
    norm_smul,EuclideanSpace.norm_single]
  have H (i j : Fin (k+3)) (hij : i≠j) :
      ⟪EuclideanSpace.single i (1:ℝ),EuclideanSpace.single j (1:ℝ)⟫_ℝ=0 := by
    rw [←EuclideanSpace.basisFun_apply,←EuclideanSpace.basisFun_apply]
    exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (k+3)) ℝ).orthonormal _ _).trans (if_neg hij)
  have h01 : (0:Fin (k+2)).succ≠(1:Fin (k+2)).succ := fun h=>Fin.zero_ne_one (Fin.succ_injective _ h)
  rw [real_inner_smul_right,H _ _ h01,
    real_inner_smul_left,real_inner_smul_right,inner_add_left,real_inner_smul_left,
    H _ _ (Fin.succ_ne_zero _),H _ _ (Fin.succ_ne_zero _)]
  simp only [mul_zero,zero_add,add_zero,Real.norm_eq_abs,abs_mul,sign_abs_one,mul_one,sq_abs]
  simp [norm_one, sq_abs]; norm_num

#print axioms thin_wall_inner
#print axioms thin_wall_norm_coord
#print axioms thin_wall_norm_diag
end RobinFull
