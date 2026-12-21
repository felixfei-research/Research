import SteklovDiameterBoundary
import SteklovConvexCellWitness
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
Actual reflection in the diameter axis. It turns the true lower graph
into an actual upper graph of a normalized convex body, preserving the
physical volume-gradient and Hausdorff-1 frontier masses. This is the
bottom-family transfer, not an extra assumption on the body.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace SharpSteklov

private def diameterMirrorPull (z : Plane) : Plane :=
  planeCart (euclideanX z) (-euclideanY z)

private theorem mirror_plane_ext {z w : Plane} (hX : euclideanX z=euclideanX w)
    (hY : euclideanY z=euclideanY w) : z=w :=
  (planeCart_reconstruct z).symm.trans ((congrArg₂ planeCart hX hY).trans (planeCart_reconstruct w))

private theorem mirror_X_add (z w : Plane) :
    euclideanX (z+w) = euclideanX z+euclideanX w := rfl
private theorem mirror_Y_add (z w : Plane) :
    euclideanY (z+w) = euclideanY z+euclideanY w := rfl
private theorem mirror_X_smul (c : ℝ) (z : Plane) :
    euclideanX (c • z) = c*euclideanX z := rfl
private theorem mirror_Y_smul (c : ℝ) (z : Plane) :
    euclideanY (c • z) = c*euclideanY z := rfl

private theorem mirror_iso_square (x y : ℝ) : ‖planeCart x y‖^2=x^2+y^2 := by
  have h0 : planeCart 0 0=0 := mirror_plane_ext rfl rfl
  have H := planeCart_dist_sq x y 0 0
  rwa [h0,dist_zero_right,sub_zero,sub_zero] at H

def actualDiameterMirror : Plane ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv :=
    { toFun := diameterMirrorPull
      invFun := diameterMirrorPull
      left_inv := fun z => by
        simp only [diameterMirrorPull,planeCart_x,planeCart_y,neg_neg,planeCart_reconstruct]
      right_inv := fun z => by
        simp only [diameterMirrorPull,planeCart_x,planeCart_y,neg_neg,planeCart_reconstruct]
      map_add' := by
        intro z w
        apply mirror_plane_ext
        · simp only [diameterMirrorPull,planeCart_x,mirror_X_add]
        · simp only [diameterMirrorPull,planeCart_y,mirror_Y_add]
          ring
      map_smul' := by
        intro c z
        apply mirror_plane_ext
        · simp only [diameterMirrorPull,planeCart_x,mirror_X_smul,RingHom.id_apply]
        · simp only [diameterMirrorPull,planeCart_y,mirror_Y_smul,RingHom.id_apply]
          ring }
  norm_map' := by
    intro z
    change ‖diameterMirrorPull z‖=‖z‖
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ)≠0)).mp
    unfold diameterMirrorPull
    rw [mirror_iso_square,← planeCart_reconstruct z,mirror_iso_square]
    simp only [planeCart_x,planeCart_y,neg_sq]

theorem actualDiameterMirror_apply_planeCart (x y : ℝ) :
    actualDiameterMirror (planeCart x y)=planeCart x (-y) := rfl

theorem actualDiameterMirror_symm_eq :
    actualDiameterMirror.symm = actualDiameterMirror := by
  apply LinearIsometryEquiv.ext
  intro z
  rfl

theorem actualDiameterMirror_apply_apply (z : Plane) :
    actualDiameterMirror (actualDiameterMirror z) = z := by
  calc
    _ = actualDiameterMirror.symm (actualDiameterMirror z) :=
      congrArg (fun e : Plane ≃ₗᵢ[ℝ] Plane => e (actualDiameterMirror z)) actualDiameterMirror_symm_eq.symm
    _ = _ := actualDiameterMirror.symm_apply_apply z

private theorem mirror_unit_horiz_cart :
    EuclideanSpace.single (0:Fin 2) (1:ℝ)=planeCart 1 0 := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  change (EuclideanSpace.single (0:Fin 2) (1:ℝ)) i=(planeCart 1 0) i
  fin_cases i <;> norm_num [planeCart,EuclideanSpace.single_apply,PiLp.toLp_apply]

private theorem mirror_unit_vert_cart :
    EuclideanSpace.single (1:Fin 2) (1:ℝ)=planeCart 0 1 := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  change (EuclideanSpace.single (1:Fin 2) (1:ℝ)) i=(planeCart 0 1) i
  fin_cases i <;> norm_num [planeCart,EuclideanSpace.single_apply,PiLp.toLp_apply]

private theorem mirror_axis_horiz :
    actualDiameterMirror (EuclideanSpace.single (0:Fin 2) (1:ℝ)) =
      EuclideanSpace.single (0:Fin 2) 1 := by
  rw [mirror_unit_horiz_cart,actualDiameterMirror_apply_planeCart,neg_zero]

private theorem mirror_axis_vert :
    actualDiameterMirror (EuclideanSpace.single (1:Fin 2) (1:ℝ)) =
      -EuclideanSpace.single (1:Fin 2) 1 := by
  rw [mirror_unit_vert_cart,actualDiameterMirror_apply_planeCart]
  apply mirror_plane_ext
  · change (0:ℝ)=-0
    simp
  · change (-1:ℝ)=-1
    rfl

private theorem mirror_lineDerivative_horizontal (u : Plane → ℝ) (z : Plane) :
    lineDeriv ℝ (u ∘ actualDiameterMirror) z (EuclideanSpace.single (0:Fin 2) (1:ℝ)) =
      lineDeriv ℝ u (actualDiameterMirror z) (EuclideanSpace.single (0:Fin 2) 1) := by
  unfold lineDeriv
  simp only [Function.comp_apply,map_add,map_smul,mirror_axis_horiz]

private theorem mirror_lineDerivative_vertical (u : Plane → ℝ) (z : Plane) :
    lineDeriv ℝ (u ∘ actualDiameterMirror) z (EuclideanSpace.single (1:Fin 2) (1:ℝ)) =
      -lineDeriv ℝ u (actualDiameterMirror z) (EuclideanSpace.single (1:Fin 2) 1) := by
  unfold lineDeriv
  simp only [Function.comp_apply,map_add,map_smul,mirror_axis_vert,smul_neg,← neg_smul]
  simpa only [neg_zero] using
    (deriv_comp_neg (f := fun t : ℝ =>
      u (actualDiameterMirror z+t • EuclideanSpace.single (1:Fin 2) (1:ℝ))) (x := (0:ℝ)))

theorem actualDiameterMirror_preserves_volume : MeasurePreserving actualDiameterMirror :=
  actualDiameterMirror.measurePreserving

theorem actualDiameterMirror_preserves_arclength :
    MeasurePreserving actualDiameterMirror (Measure.hausdorffMeasure 1) (Measure.hausdorffMeasure 1) :=
  actualDiameterMirror.toIsometryEquiv.measurePreserving_hausdorffMeasure 1

namespace DiameterAlignedBody

def actualMirroredBody (K : DiameterAlignedBody) : DiameterAlignedBody where
  carrier := actualDiameterMirror '' K.carrier
  compact := K.compact.image actualDiameterMirror.continuous
  convex := K.convex.linear_image actualDiameterMirror.toLinearEquiv.toLinearMap
  solid := by
    obtain ⟨z,hz⟩ := K.solid
    refine ⟨actualDiameterMirror z,?_⟩
    have hImage : (fun w : Plane => actualDiameterMirror w) '' interior K.carrier =
        interior ((fun w : Plane => actualDiameterMirror w) '' K.carrier) :=
      actualDiameterMirror.toHomeomorph.image_interior _
    change actualDiameterMirror z ∈ interior ((fun w : Plane => actualDiameterMirror w) '' K.carrier)
    rw [← hImage]
    exact ⟨z,hz,rfl⟩
  left_point := ⟨planeCart 0 0,K.left_point,by simp [actualDiameterMirror_apply_planeCart]⟩
  right_point := ⟨planeCart 1 0,K.right_point,by simp [actualDiameterMirror_apply_planeCart]⟩
  diameter_le_one := by
    rw [actualDiameterMirror.isometry.diam_image]
    exact K.diameter_le_one

private theorem mirror_vertical_mem_iff (K : DiameterAlignedBody) (x y : ℝ) :
    y ∈ K.actualMirroredBody.verticalSection x ↔ -y ∈ K.verticalSection x := by
  change planeCart x y ∈ actualDiameterMirror '' K.carrier ↔ planeCart x (-y) ∈ K.carrier
  constructor
  · rintro ⟨z,hz,hEq⟩
    have H := congrArg actualDiameterMirror hEq
    rw [actualDiameterMirror_apply_apply,actualDiameterMirror_apply_planeCart] at H
    exact H ▸ hz
  · intro h
    exact ⟨_,h,by rw [actualDiameterMirror_apply_planeCart,neg_neg]⟩

theorem actual_mirrored_roof_eq (K : DiameterAlignedBody) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    K.actualMirroredBody.roof x = -K.floor x := by
  have f := K.floor_mem hx
  have H : -K.floor x ∈ K.actualMirroredBody.verticalSection x :=
    (mirror_vertical_mem_iff K x (-K.floor x)).2 (by simpa only [neg_neg] using f)
  have hLo := K.actualMirroredBody.le_roof H
  have hS : -(K.actualMirroredBody.roof x) ∈ K.verticalSection x :=
    (mirror_vertical_mem_iff K x (K.actualMirroredBody.roof x)).1 (K.actualMirroredBody.roof_mem hx)
  exact le_antisymm (by linarith only [K.floor_le hS]) hLo

theorem actual_mirrored_floor_eq (K : DiameterAlignedBody) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    K.actualMirroredBody.floor x = -K.roof x := by
  have r := K.roof_mem hx
  have H : -K.roof x ∈ K.actualMirroredBody.verticalSection x :=
    (mirror_vertical_mem_iff K x (-K.roof x)).2 (by simpa only [neg_neg] using r)
  have hUp := K.actualMirroredBody.floor_le H
  have hS : -(K.actualMirroredBody.floor x) ∈ K.verticalSection x :=
    (mirror_vertical_mem_iff K x (K.actualMirroredBody.floor x)).1 (K.actualMirroredBody.floor_mem hx)
  exact le_antisymm hUp (by linarith only [K.le_roof hS])

theorem actual_mirrored_width_eq (K : DiameterAlignedBody) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    K.actualMirroredBody.width x = K.width x := by
  simp only [width,K.actual_mirrored_roof_eq hx,K.actual_mirrored_floor_eq hx]
  ring

theorem actual_mirror_true_body_form (K : DiameterAlignedBody) (t : ℝ) (u : Plane → ℝ) :
    K.actualSteklovProbeForm t (u ∘ actualDiameterMirror) =
      K.actualMirroredBody.actualSteklovProbeForm t u := by
  let R := actualDiameterMirror
  have hM : MeasurableEmbedding R := R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hD : R '' interior K.carrier = interior K.actualMirroredBody.carrier :=
    R.toHomeomorph.image_interior _
  have hF : R '' frontier K.carrier = frontier K.actualMirroredBody.carrier :=
    R.toHomeomorph.image_frontier _
  unfold actualSteklovProbeForm actualEuclideanWeakEnergy actualBodyBoundaryMass
  rw [← hD,← hF]
  simp only [mirror_lineDerivative_horizontal,mirror_lineDerivative_vertical,neg_sq]
  rw [actualDiameterMirror_preserves_volume.setIntegral_image_emb hM,
    actualDiameterMirror_preserves_arclength.setIntegral_image_emb hM]
  rfl

#print axioms actual_mirrored_width_eq
#print axioms actual_mirror_true_body_form
end DiameterAlignedBody
end SharpSteklov
