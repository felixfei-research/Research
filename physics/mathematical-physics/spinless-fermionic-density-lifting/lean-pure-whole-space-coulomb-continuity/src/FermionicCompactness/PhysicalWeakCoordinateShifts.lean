import FermionicCompactness.ConfigurationCartesianChart
import FermionicReservoir.WeakKineticFromPairing
import FermionicReservoir.LatticeAllParticleShift

/-!
# The actual configuration coordinate bound follows from genuine weak H¹

There is no finite-difference premise. The proved Cartesian chart reduces
one physical configuration direction to the verified one-body weak derivative
bound, with the same derivative energy. Translational invariance supplies
the negative direction exactly.
-/
open MeasureTheory Set Filter
open scoped ContDiff
namespace FermionicCompactness
set_option maxHeartbeats 750000

variable {d n : ℕ}

theorem physicalWeakDerivative_to_flattenedCoordinate (p : PhysicalAxis d n)
    (u a : PhysicalConfig d n → ℝ)
    (ha : FermionicReservoir.IsWeakDirectionalDerivative (μ := volume)
      (FermionicReservoir.latticeCoordinateDirection p.1 p.2) u a) :
    FermionicReservoir.IsWeakEuclidCoordDerivative (flattenedCoordinates d n p)
      (u ∘ (euclideanConfiguration d n).symm) (a ∘ (euclideanConfiguration d n).symm) := by
  let e := euclideanConfiguration d n
  let E := euclideanConfigurationCLE d n
  let v := FermionicReservoir.latticeCoordinateDirection p.1 p.2
  let w := EuclideanSpace.single (flattenedCoordinates d n p) (1 : ℝ)
  have hMP : MeasurePreserving e (volume : Measure (PhysicalConfig d n))
      (volume : Measure (PhysicalPoint (flattenedDim d n))) :=
    euclideanConfiguration_preserving d n
  have hEe (x : PhysicalConfig d n) : E x = e x := rfl
  intro φ hφ hK
  have hC : ContDiff ℝ ∞ (φ ∘ E) := hφ.comp E.contDiff
  have hCpt : HasCompactSupport (φ ∘ E) := by
    apply HasCompactSupport.of_support_subset_isCompact (hK.isCompact.image E.symm.continuous)
    intro X hx
    exact ⟨E X,subset_tsupport _ hx,E.symm_apply_apply X⟩
  have hChain (x : PhysicalConfig d n) :
      fderiv ℝ (φ ∘ E) x v = fderiv ℝ φ (e x) w := by
    have hx :=
      ((hφ.differentiable (by simp) (E x)).hasFDerivAt).comp x E.toContinuousLinearMap.hasFDerivAt
    rw [hx.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ φ (E x) (E v) = fderiv ℝ φ (e x) w
    rw [show E v = w from euclideanConfigurationCLE_basis p, euclideanConfigurationCLE_apply]
  calc
    _ = ∫ x, fderiv ℝ φ (e x) w * u x := by
      simpa only [Function.comp_apply, e.symm_apply_apply] using
        (hMP.integral_comp' (fun z => fderiv ℝ φ z w * (u ∘ e.symm) z)).symm
    _ = ∫ x, fderiv ℝ (φ ∘ E) x v * u x := by simp_rw [hChain]
    _ = -(∫ x, (φ ∘ E) x * a x) := ha _ hC hCpt
    _ = -(∫ z, φ z * (a ∘ e.symm) z) := by
      apply congrArg Neg.neg
      simpa only [Function.comp_apply, e.symm_apply_apply, hEe] using
        hMP.integral_comp' (fun z => φ z * (a ∘ e.symm) z)

private theorem flattened_physical_axis_shift (p : PhysicalAxis d n)
    (X : PhysicalConfig d n) (h : ℝ) :
    euclideanConfiguration d n (X + h • FermionicReservoir.latticeCoordinateDirection p.1 p.2) =
      euclideanConfiguration d n X + EuclideanSpace.single (flattenedCoordinates d n p) h := by
  change euclideanConfigurationCLE d n (X+h • FermionicReservoir.latticeCoordinateDirection p.1 p.2) =
    euclideanConfigurationCLE d n X + _
  rw [map_add, map_smul, euclideanConfigurationCLE_basis p]
  congr 1
  apply PiLp.ext
  intro i
  by_cases hi : i = flattenedCoordinates d n p <;>
    simp [PiLp.smul_apply, EuclideanSpace.single_apply, hi]

theorem physical_coordinate_positive_shift_from_actual_weak (p : PhysicalAxis d n)
    (u a : PhysicalConfig d n → ℝ) (hu : Measurable u) (ha : Measurable a)
    (hI : Integrable (fun X => u X^2) volume) (haI : Integrable (fun X => a X^2) volume)
    (hWeak : FermionicReservoir.IsWeakDirectionalDerivative (μ := volume)
      (FermionicReservoir.latticeCoordinateDirection p.1 p.2) u a) {h : ℝ} (hh : 0 < h) :
    (∫ X, (u (X+h • FermionicReservoir.latticeCoordinateDirection p.1 p.2)-u X)^2) ≤
      h^2*∫ X, a X^2 := by
  let e := euclideanConfiguration d n
  let v := FermionicReservoir.latticeCoordinateDirection p.1 p.2
  let w := EuclideanSpace.single (flattenedCoordinates d n p) h
  let F (z : PhysicalPoint (flattenedDim d n)) := (u (e.symm (z+w))-u (e.symm z))^2
  have hMP : MeasurePreserving e (volume : Measure (PhysicalConfig d n))
      (volume : Measure (PhysicalPoint (flattenedDim d n))) :=
    euclideanConfiguration_preserving d n
  have hInv := MeasurePreserving.symm e hMP
  have hBack (X : PhysicalConfig d n) : e.symm (e X+w) = X+h • v := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (flattened_physical_axis_shift p X h).symm
  have hBound := FermionicReservoir.weakEuclidCoordinate_positive_shift_sq_le
    (flattenedCoordinates d n p) (u ∘ e.symm) (a ∘ e.symm)
    (hu.comp e.symm.measurable) (ha.comp e.symm.measurable)
    (hInv.integrable_comp_of_integrable hI) (hInv.integrable_comp_of_integrable haI)
    (physicalWeakDerivative_to_flattenedCoordinate p u a hWeak) hh
  calc
    _ = ∫ z, F z := by
      simpa only [F, hBack, e.symm_apply_apply, Function.comp_apply] using
        hMP.integral_comp' F
    _ ≤ h^2 * ∫ z, a (e.symm z)^2 := hBound
    _ = _ := congrArg (fun b : ℝ => h^2*b) (hInv.integral_comp' (fun X => a X^2))

theorem physical_coordinate_shift_from_actual_weak (p : PhysicalAxis d n)
    (u a : PhysicalConfig d n → ℝ) (hu : Measurable u) (ha : Measurable a)
    (hI : Integrable (fun X => u X^2) volume) (haI : Integrable (fun X => a X^2) volume)
    (hWeak : FermionicReservoir.IsWeakDirectionalDerivative (μ := volume)
      (FermionicReservoir.latticeCoordinateDirection p.1 p.2) u a) (h : ℝ) :
    (∫ X, (u (X+h • FermionicReservoir.latticeCoordinateDirection p.1 p.2)-u X)^2) ≤
      h^2*∫ X, a X^2 := by
  rcases lt_trichotomy h 0 with hn | hz | hp
  · let v := FermionicReservoir.latticeCoordinateDirection p.1 p.2
    let T (X : PhysicalConfig d n) := X+h • v
    let F (X : PhysicalConfig d n) := (u (X+(-h) • v)-u X)^2
    have hMeas := FermionicReservoir.physicalConfiguration_translation_preserving (h • v)
    have hPt (X : PhysicalConfig d n) : F (T X) = (u (X+h • v)-u X)^2 := by
      have hre : (X+h • v)+(-h) • v = X := by simp [neg_smul]
      simp only [F, T, hre]
      ring
    calc
      _ = ∫ X, F (T X) := integral_congr_ae (Eventually.of_forall (fun X => (hPt X).symm))
      _ = ∫ X, F X := hMeas.integral_comp (MeasurableEquiv.addRight (h • v)).measurableEmbedding F
      _ ≤ (-h)^2*∫ X, a X^2 := physical_coordinate_positive_shift_from_actual_weak p
        u a hu ha hI haI hWeak (neg_pos.mpr hn)
      _ = _ := by ring
  · simp [hz]
  · exact physical_coordinate_positive_shift_from_actual_weak p u a hu ha hI haI hWeak hp

end FermionicCompactness
