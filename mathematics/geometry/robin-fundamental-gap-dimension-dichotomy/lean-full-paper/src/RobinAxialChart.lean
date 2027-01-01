import RobinUniformTransverseBound
import RobinCapsuleGeometry
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable (d : ℕ)
set_option maxHeartbeats 800000
def tailLinear : Point (d+1) →ₗ[ℝ] Point (d+2) where
  toFun y := WithLp.toLp 2 (Fin.cons 0 (fun i=>y i))
  map_add' y z := by ext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [PiLp.add_apply]
  map_smul' a y := by ext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [PiLp.smul_apply]
def tailEmbed : Point (d+1) →L[ℝ] Point (d+2) := (tailLinear d).toContinuousLinearMap
theorem tail_embed_zero (y : Point (d+1)) : tailEmbed d y 0=0 := rfl
theorem tail_embed_succ (y : Point (d+1)) (i : Fin (d+1)) : tailEmbed d y i.succ=y i := rfl
theorem tail_embed_norm (y : Point (d+1)) : ‖tailEmbed d y‖=‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Fin.sum_univ_succ,tail_embed_zero,tail_embed_succ,zero_pow (by decide : (2:ℕ)≠0),zero_add]
def axialJoin (x : ℝ) (y : Point (d+1)) : Point (d+2) := EuclideanSpace.single 0 x+tailEmbed d y
theorem axial_join_coordinates (x : ℝ) (y : Point (d+1)) :
    RobinCapsule.splitCoordinates d (axialJoin d x y)=(x,y) := by
  apply Prod.ext
  · change axialJoin d x y 0=x
    simp [axialJoin,PiLp.add_apply,tail_embed_zero,EuclideanSpace.single_apply]
  · ext i
    change axialJoin d x y ((0:Fin (d+2)).succAbove i)=y i
    rw [Fin.succAbove_zero]
    simp [axialJoin,PiLp.add_apply,tail_embed_succ,EuclideanSpace.single_apply,Fin.succ_ne_zero]
theorem axial_join_eq (x : ℝ) (y : Point (d+1)) :
    axialJoin d x y=(RobinCapsule.splitCoordinates d).symm (x,y) :=
  (RobinCapsule.splitCoordinates d).injective (by rw [axial_join_coordinates,MeasurableEquiv.apply_symm_apply])

theorem axial_slice_smooth {f : Point (d+2)→ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ) :
    ContDiff ℝ 1 (fun y=>f (axialJoin d x y)) :=
  hf.comp (contDiff_const.add (tailEmbed d).contDiff)
theorem axial_slice_partial {f : Point (d+2)→ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ) (y : Point (d+1)) (i : Fin (d+1)) :
    bulkPartial i (fun z=>f (axialJoin d x z)) y=bulkPartial i.succ f (axialJoin d x y) := by
  have h := ((hf.differentiable (by norm_num) _).hasFDerivAt.comp y
    ((tailEmbed d).hasFDerivAt.const_add (EuclideanSpace.single 0 x))).fderiv
  change fderiv ℝ (fun z=>f (axialJoin d x z)) y=(fderiv ℝ f (axialJoin d x y)).comp (tailEmbed d) at h
  unfold bulkPartial
  change fderiv ℝ (fun z=>f (axialJoin d x z)) y _=_
  rw [h,ContinuousLinearMap.comp_apply]
  have he : tailEmbed d (EuclideanSpace.single i (1:ℝ))=EuclideanSpace.single i.succ (1:ℝ) := by
    ext j
    refine Fin.cases ?_ (fun j=>?_) j
    · simp [tail_embed_zero,EuclideanSpace.single_apply,Ne.symm (Fin.succ_ne_zero i)]
    · simp [tail_embed_succ,EuclideanSpace.single_apply]
  rw [he]
#print axioms tail_embed_norm
#print axioms axial_join_coordinates
#print axioms axial_join_eq
#print axioms axial_slice_smooth
#print axioms axial_slice_partial
end RobinFull
