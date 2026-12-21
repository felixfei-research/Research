import SteklovActualCollarRotation
import SteklovEuclideanWeakEnergy

/-!
Rotation of the *actual weak Euclidean volume form*: derivative
components computed in the straightened physical frame have the
same summed squares after pulling a Lipschitz probe back by the
rotation. This uses actual line derivatives, Rademacher, and
Lebesgue measure preservation, not an abstract energy proxy.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace SharpSteklov

private def axisUnit (i : Fin 2) : Plane := EuclideanSpace.single i (1 : ℝ)

private theorem planeCart_axes (x y : ℝ) :
    planeCart x y = x • axisUnit 0 + y • axisUnit 1 := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  change (planeCart x y) i = (x • axisUnit 0 + y • axisUnit 1) i
  fin_cases i <;>
    norm_num [planeCart,axisUnit,PiLp.toLp_apply,PiLp.add_apply,PiLp.smul_apply,
      EuclideanSpace.single_apply]

private theorem axisUnit_zero : axisUnit 0 = planeCart 1 0 := by
  rw [planeCart_axes]
  simp

private theorem axisUnit_one : axisUnit 1 = planeCart 0 1 := by
  rw [planeCart_axes]
  simp

private theorem actual_frame_cart_coordinate (s x y : ℝ) :
    actualCollarFrame s (planeCart x y) =
      planeCart (collarLongitudinal s x y) (collarVertical s x y) := rfl

private theorem scalar_linear_form_squares_rotation (s : ℝ) (A : Plane →L[ℝ] ℝ) :
    (A (actualCollarFrame s (axisUnit 0)))^2 + (A (actualCollarFrame s (axisUnit 1)))^2 =
      (A (axisUnit 0))^2+(A (axisUnit 1))^2 := by
  let R := Real.sqrt (1+s^2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hS : R^2=1+s^2 := Real.sq_sqrt (by positivity)
  let a := A (axisUnit 0)
  let b := A (axisUnit 1)
  have H₀ : A (actualCollarFrame s (axisUnit 0)) = (a-s*b)/R := by
    conv_lhs =>
      rw [axisUnit_zero,actual_frame_cart_coordinate,planeCart_axes]
      simp only [map_add,map_smul]
    change ((1+s*0)/R)*a+((0-s*1)/R)*b = (a-s*b)/R
    ring
  have H₁ : A (actualCollarFrame s (axisUnit 1)) = (s*a+b)/R := by
    conv_lhs =>
      rw [axisUnit_one,actual_frame_cart_coordinate,planeCart_axes]
      simp only [map_add,map_smul]
    change ((0+s*1)/R)*a+((1-s*0)/R)*b = (s*a+b)/R
    ring
  rw [H₀,H₁,div_pow,div_pow,← add_div,hS]
  apply (div_eq_iff (by positivity : 1+s^2 ≠ 0)).2
  dsimp only [a,b]
  ring

private def actualRotatingLineDensity (u : Plane → ℝ) (z : Plane) : ℝ :=
  (lineDeriv ℝ u z (axisUnit 0))^2+(lineDeriv ℝ u z (axisUnit 1))^2

theorem actual_clamped_frame_preserves_euclidean_bulk {u : Plane → ℝ} {L : ℝ≥0}
    (hU : LipschitzWith L u) (s : ℝ) (D : Set Plane) :
    actualEuclideanWeakEnergy ((actualCollarFrame s) ⁻¹' D) (u ∘ actualCollarFrame s) =
      actualEuclideanWeakEnergy D u := by
  let R := actualCollarFrame s
  let R' : Plane ≃L[ℝ] Plane := R.toContinuousLinearEquiv
  have hMP : MeasurePreserving R := actualCollarFrame_volume_preserving s
  have heq : actualRotatingLineDensity (u ∘ R) =ᵐ[volume] actualRotatingLineDensity u ∘ R := by
    filter_upwards [hMP.quasiMeasurePreserving.ae hU.ae_differentiableAt] with z hz
    have hD : HasFDerivAt (u ∘ R)
        ((fderiv ℝ u (R z)).comp (R' : Plane →L[ℝ] Plane)) z :=
      hz.hasFDerivAt.comp z R'.hasFDerivAt
    have hD' := hD.differentiableAt
    change actualRotatingLineDensity (u ∘ R) z = actualRotatingLineDensity u (R z)
    unfold actualRotatingLineDensity
    rw [hD'.lineDeriv_eq_fderiv,hD'.lineDeriv_eq_fderiv,
      hz.lineDeriv_eq_fderiv,hz.lineDeriv_eq_fderiv,hD.fderiv]
    exact scalar_linear_form_squares_rotation s (fderiv ℝ u (R z))
  have hM : MeasurableEmbedding R := R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  change (∫ z in R ⁻¹' D, actualRotatingLineDensity (u ∘ R) z) =
    ∫ z in D, actualRotatingLineDensity u z
  calc
    _ = ∫ z in R ⁻¹' D, (actualRotatingLineDensity u ∘ R) z :=
      integral_congr_ae (ae_restrict_of_ae heq)
    _ = _ := hMP.setIntegral_preimage_emb hM (actualRotatingLineDensity u) D

#print axioms actual_clamped_frame_preserves_euclidean_bulk
end SharpSteklov
