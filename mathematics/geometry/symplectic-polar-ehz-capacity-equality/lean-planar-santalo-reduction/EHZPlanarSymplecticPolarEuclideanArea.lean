import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-!
The two one-sided polar bodies attached to an actual real plane set use
the same Lebesgue area. The change from dot-product polarity to the
standard symplectic order is an actual determinant-one quarter turn.
No Blaschke--Santalo theorem or capacity statement is used here.
-/

noncomputable section
open Set MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace EHZQuarterTurn

def planarCoordinateEuclideanPolar (X : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {v | ∀ u ∈ X, u.1 * v.1 + u.2 * v.2 ≤ 1}

def planarCoordinateSymplecticPolar (X : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {v | ∀ u ∈ X, u.1 * v.2 - u.2 * v.1 ≤ 1}

private def inverseQuarterTurn (z : ℝ × ℝ) : ℝ × ℝ := (z.2, -z.1)

private theorem volume_preimage_inverseQuarterTurn (S : Set (ℝ × ℝ)) :
    (volume : Measure (ℝ × ℝ)) (inverseQuarterTurn ⁻¹' S) = volume S := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let R : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' !![(0 : ℝ), 1; -1, 0]
  have hD : LinearMap.det R = 1 := by
    change LinearMap.det (Matrix.toLin' !![(0 : ℝ), 1; -1, 0]) = 1
    rw [LinearMap.det_toLin', Matrix.det_fin_two_of]
    norm_num
  have hDne : LinearMap.det R ≠ 0 := by
    rw [hD]
    exact one_ne_zero
  have hR (u : Fin 2 → ℝ) : e (R u) = inverseQuarterTurn (e u) := by
    change (R u 0, R u 1) = (u 1, -u 0)
    apply Prod.ext
    · change (Matrix.toLin' !![(0 : ℝ), 1; -1, 0] u) 0 = u 1
      rw [Matrix.toLin'_apply]
      change (∑ j : Fin 2, (!![(0 : ℝ), 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 j * u j) = u 1
      simp [Fin.sum_univ_two]
    · change (Matrix.toLin' !![(0 : ℝ), 1; -1, 0] u) 1 = -u 0
      rw [Matrix.toLin'_apply]
      change (∑ j : Fin 2, (!![(0 : ℝ), 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 j * u j) = -u 0
      simp [Fin.sum_univ_two]
  have hP : MeasurePreserving e := volume_preserving_finTwoArrow ℝ
  have hvol (T : Set (ℝ × ℝ)) :
      (volume : Measure (ℝ × ℝ)) T = (volume : Measure (Fin 2 → ℝ)) (e ⁻¹' T) := by
    calc
      _ = ((volume : Measure (Fin 2 → ℝ)).map e) T := by rw [hP.map_eq]
      _ = _ := e.map_apply T
  have hPre : e ⁻¹' (inverseQuarterTurn ⁻¹' S) = R ⁻¹' (e ⁻¹' S) := by
    ext u
    change inverseQuarterTurn (e u) ∈ S ↔ e (R u) ∈ S
    rw [hR u]
  calc
    _ = (volume : Measure (Fin 2 → ℝ)) (e ⁻¹' (inverseQuarterTurn ⁻¹' S)) := hvol _
    _ = (volume : Measure (Fin 2 → ℝ)) (R ⁻¹' (e ⁻¹' S)) := by rw [hPre]
    _ = (volume : Measure (Fin 2 → ℝ)) (e ⁻¹' S) := by
      rw [Measure.addHaar_preimage_linearMap (volume : Measure (Fin 2 → ℝ)) hDne (e ⁻¹' S),
        hD, inv_one, abs_one, ENNReal.ofReal_one, one_mul]
    _ = (volume : Measure (ℝ × ℝ)) S := (hvol S).symm

/-- The actual planar symplectic polar has exactly the area of the
Euclidean dot-product polar, under the same Lebesgue measure. -/
theorem planar_symplectic_polar_area_eq_euclidean_polar_area (X : Set (ℝ × ℝ)) :
    (volume : Measure (ℝ × ℝ)).real (planarCoordinateSymplecticPolar X) =
      (volume : Measure (ℝ × ℝ)).real (planarCoordinateEuclideanPolar X) := by
  have hEq : planarCoordinateSymplecticPolar X =
      inverseQuarterTurn ⁻¹' planarCoordinateEuclideanPolar X := by
    ext v
    change (∀ u ∈ X, u.1 * v.2 - u.2 * v.1 ≤ 1) ↔
      (∀ u ∈ X, u.1 * v.2 + u.2 * (-v.1) ≤ 1)
    simp only [mul_neg, sub_eq_add_neg]
  rw [hEq, measureReal_def, measureReal_def, volume_preimage_inverseQuarterTurn]

end EHZQuarterTurn

#print axioms EHZQuarterTurn.planar_symplectic_polar_area_eq_euclidean_polar_area
