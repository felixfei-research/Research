import SteklovNonthinSecantMesh
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
The actual Euclidean coordinate frame of the nonthin collar.
Rotations preserve the planar volume and the literal Euclidean
Hausdorff boundary measure. If every original-graph secant lies
in a narrow slope window, the rotated longitudinal projection
does not collapse its length and the rotated tilt is small.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped Topology
namespace SharpSteklov

private def collarNorm (s : ℝ) : ℝ := Real.sqrt (1+s^2)

private theorem collarNorm_pos (s : ℝ) : 0 < collarNorm s :=
  Real.sqrt_pos.2 (by positivity)

private theorem collarNorm_sq (s : ℝ) : (collarNorm s)^2 = 1+s^2 :=
  Real.sq_sqrt (by positivity)

private theorem collarNorm_nonneg_one (s : ℝ) : 1 ≤ collarNorm s := by
  simpa only [collarNorm,Real.sqrt_one] using
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg s) : (1 : ℝ) ≤ 1+s^2)

private theorem collarNorm_neg (s : ℝ) : collarNorm (-s) = collarNorm s := by simp [collarNorm]

def collarLongitudinal (s x y : ℝ) : ℝ := (x+s*y)/collarNorm s
def collarVertical (s x y : ℝ) : ℝ := (y-s*x)/collarNorm s

private def collarPull (s : ℝ) (z : Plane) : Plane :=
  planeCart (collarLongitudinal s (euclideanX z) (euclideanY z))
    (collarVertical s (euclideanX z) (euclideanY z))

private theorem plane_ext_coordinates {z w : Plane}
    (hx : euclideanX z=euclideanX w) (hy : euclideanY z=euclideanY w) : z=w :=
  (planeCart_reconstruct z).symm.trans ((congrArg₂ planeCart hx hy).trans (planeCart_reconstruct w))

private theorem planeCart_norm_sq_coord (x y : ℝ) : ‖planeCart x y‖^2 = x^2+y^2 := by
  have h0 : planeCart 0 0 = 0 := plane_ext_coordinates rfl rfl
  have h := planeCart_dist_sq x y 0 0
  rwa [h0,dist_zero_right,sub_zero,sub_zero] at h

private theorem collarPull_neg_cancel (s : ℝ) (z : Plane) :
    collarPull (-s) (collarPull s z) = z := by
  let x := euclideanX z
  let y := euclideanY z
  let R := collarNorm s
  have hR : 0 < R := collarNorm_pos s
  have hS : R^2=1+s^2 := collarNorm_sq s
  apply plane_ext_coordinates
  · simp only [collarPull,planeCart_x,planeCart_y,collarLongitudinal,collarVertical,collarNorm_neg]
    change (((x+s*y)/R)+(-s)*((y-s*x)/R))/R=x
    calc
      _ = (x+s*y-s*(y-s*x))/R^2 := by field_simp [hR.ne'] <;> ring
      _ = _ := by rw [hS]; apply (div_eq_iff (by positivity : 1+s^2 ≠ 0)).2; ring
  · simp only [collarPull,planeCart_x,planeCart_y,collarLongitudinal,collarVertical,collarNorm_neg]
    change (((y-s*x)/R)-(-s)*((x+s*y)/R))/R=y
    calc
      _ = (y-s*x+s*(x+s*y))/R^2 := by field_simp [hR.ne'] <;> ring
      _ = _ := by rw [hS]; apply (div_eq_iff (by positivity : 1+s^2 ≠ 0)).2; ring

private theorem collar_X_add (z w : Plane) :
    euclideanX (z+w) = euclideanX z + euclideanX w := rfl
private theorem collar_Y_add (z w : Plane) :
    euclideanY (z+w) = euclideanY z + euclideanY w := rfl
private theorem collar_X_smul (c : ℝ) (z : Plane) :
    euclideanX (c • z) = c * euclideanX z := rfl
private theorem collar_Y_smul (c : ℝ) (z : Plane) :
    euclideanY (c • z) = c * euclideanY z := rfl

def actualCollarFrame (s : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv :=
    { toFun := collarPull s
      invFun := collarPull (-s)
      left_inv := collarPull_neg_cancel s
      right_inv := by
        intro z
        simpa only [neg_neg] using collarPull_neg_cancel (-s) z
      map_add' := by
        intro z w
        apply plane_ext_coordinates
        · simp only [collarPull,planeCart_x,collarLongitudinal,collar_X_add,collar_Y_add]
          ring
        · simp only [collarPull,planeCart_y,collarVertical,collar_X_add,collar_Y_add]
          ring
      map_smul' := by
        intro c z
        apply plane_ext_coordinates
        · simp only [collarPull,planeCart_x,collarLongitudinal,collar_X_smul,collar_Y_smul,RingHom.id_apply]
          ring
        · simp only [collarPull,planeCart_y,collarVertical,collar_X_smul,collar_Y_smul,RingHom.id_apply]
          ring }
  norm_map' := by
    intro z
    change ‖collarPull s z‖ = ‖z‖
    have hR : 0 < collarNorm s := collarNorm_pos s
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    unfold collarPull
    rw [planeCart_norm_sq_coord,← planeCart_reconstruct z,planeCart_norm_sq_coord]
    simp only [planeCart_x,planeCart_y,collarLongitudinal,collarVertical]
    rw [div_pow,div_pow,← add_div,collarNorm_sq]
    apply (div_eq_iff (by positivity : 1+s^2 ≠ 0)).2
    ring

theorem actualCollarFrame_volume_preserving (s : ℝ) :
    MeasurePreserving (actualCollarFrame s) := (actualCollarFrame s).measurePreserving

theorem actualCollarFrame_arclength_preserving (s : ℝ) :
    MeasurePreserving (actualCollarFrame s)
      (Measure.hausdorffMeasure 1) (Measure.hausdorffMeasure 1) :=
  (actualCollarFrame s).toIsometryEquiv.measurePreserving_hausdorffMeasure 1

theorem actual_rotated_boundary_secant_controls {f : ℝ → ℝ} {s η x y : ℝ}
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hxy : x < y)
    (hSlope : |collarSecant f x y-s| ≤ η) :
    (1-η/2)*(collarNorm s)*(y-x) ≤
        collarLongitudinal s y (f y)-collarLongitudinal s x (f x) ∧
    |collarVertical s y (f y)-collarVertical s x (f x)| ≤
      (2*η)*(collarLongitudinal s y (f y)-collarLongitudinal s x (f x)) := by
  let R := collarNorm s
  let d := y-x
  let E := f y-f x-s*d
  have hR : 0 < R := collarNorm_pos s
  have hRd : R^2=1+s^2 := collarNorm_sq s
  have hR₁ : 1 ≤ R := collarNorm_nonneg_one s
  have hd : 0 < d := sub_pos.mpr hxy
  have hE : |E| ≤ η*d := by
    have hEq : (f y-f x)/d-s=E/d := by dsimp only [E]; field_simp [hd.ne'] <;> ring
    change |(f y-f x)/d-s| ≤ η at hSlope
    rw [hEq,abs_div,abs_of_pos hd] at hSlope
    exact (div_le_iff₀ hd).mp hSlope
  have hlong : collarLongitudinal s y (f y)-collarLongitudinal s x (f x) =
      ((1+s^2)*d+s*E)/R := by
    dsimp only [collarLongitudinal,R,d,E]
    ring
  have hshort : collarVertical s y (f y)-collarVertical s x (f x) = E/R := by
    dsimp only [collarVertical,R,d,E]
    ring
  have hs : 2 * |s| ≤ 1+s^2 := by
    have h := sq_nonneg (|s|-1)
    nlinarith only [h,sq_abs s]
  have hE' : -(η/2*(1+s^2)*d) ≤ s*E := by
    have hf : |s*E| ≤ η/2*(1+s^2)*d := by
      rw [abs_mul]
      calc
        _ ≤ |s| * (η*d) := mul_le_mul_of_nonneg_left hE (abs_nonneg s)
        _ = (2 * |s|)*(η*d/2) := by ring
        _ ≤ (1+s^2)*(η*d/2) :=
          mul_le_mul_of_nonneg_right hs (div_nonneg (mul_nonneg hη hd.le) (by norm_num))
        _ = _ := by ring
    simpa only [neg_neg] using neg_le_neg ((neg_le_abs (s*E)).trans hf)
  have hL : (1-η/2)*R*d ≤ collarLongitudinal s y (f y)-collarLongitudinal s x (f x) := by
    rw [hlong]
    apply (le_div_iff₀ hR).2
    calc
      _ = (1-η/2)*(1+s^2)*d := by rw [← hRd]; ring
      _ ≤ _ := by nlinarith only [hE']
  refine ⟨hL,?_⟩
  rw [hshort,abs_div,abs_of_pos hR]
  calc
    _ ≤ (η*d)/R := div_le_div_of_nonneg_right hE hR.le
    _ ≤ η*d := (div_le_iff₀ hR).2 (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hR₁ (mul_nonneg hη hd.le))
    _ ≤ 2*η*((1-η/2)*R*d) := by
      have h₁ : (1 : ℝ) ≤ 2*(1-η/2) := by linarith only [hη₁]
      have h₂ : (1 : ℝ) ≤ 2*(1-η/2)*R := by
        calc
          _ ≤ 2*(1-η/2) := h₁
          _ = 2*(1-η/2)*1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hR₁ (zero_le_one.trans h₁)
      have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hη hd.le)
      calc
        _ ≤ (2*(1-η/2)*R)*(η*d) := by simpa only [one_mul] using h₃
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num) hη)

#print axioms actualCollarFrame_volume_preserving
#print axioms actualCollarFrame_arclength_preserving
#print axioms actual_rotated_boundary_secant_controls
end SharpSteklov
