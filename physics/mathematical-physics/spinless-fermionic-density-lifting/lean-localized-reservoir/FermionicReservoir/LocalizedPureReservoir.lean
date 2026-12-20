import FermionicReservoir.LatticeReservoirKineticSum
import FermionicReservoir.PositiveDifferencesCompactTests
import FermionicReservoir.WeakKineticFromPairing

/-!
# Literal localized pure fermionic reservoir in positive dimension

The very same explicit real lattice Slater merge has all properties: actual
weak square-integrable derivatives in every physical particle coordinate,
the δ^{-2} kinetic bound, root-mass/N norm, exact one-body density, literal
antisymmetry, and pointwise vanishing whenever the square root of the sum of squared pair distances
exceeds δ/2. Inputs are only the original root and its genuine weak H¹
coordinate derivatives. No supplied state, density, coordinate shift
bound, localized cell derivatives, or integrated phase data.
-/
open MeasureTheory Filter Set
open scoped BigOperators ContDiff
namespace FermionicReservoir

set_option maxHeartbeats 800000
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
private abbrev Config (d n : ℕ) := Fin (n+1) → Euc d

theorem latticeReservoir_actual_weak_coordinate_kinetic {d n : ℕ} {δ : ℝ}
    (hδ : 0 < δ)
    (a : AxisCell d → ℝ) (haM : Measurable a) (ha : ∀ z, 0 ≤ a z)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (q : Fin (d+1) → Euc d → ℝ) (hqM : ∀ i, Measurable (q i))
    (hqI : ∀ i, Integrable (fun x => (q i x)^2) volume)
    (hW : ∀ i, IsWeakEuclidCoordDerivative i (a ∘ axisSplit d) (q i)) :
    ∃ g : Fin (n+1) → Fin (d+1) → Config d n → ℝ,
      (∀ j i, Measurable (g j i) ∧ Integrable (fun X => (g j i X)^2) volume ∧
        IsWeakDirectionalDerivative (μ := (volume : Measure (Config d n))) (latticeCoordinateDirection j i)
          (latticeReservoir δ a) (g j i)) ∧
      (∑ j, ∑ i, ∫ X, (g j i X)^2) ≤ localizedPureReservoirKineticConstant n d *
        actualRootKineticPlusLocalization δ a q := by
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  let ψ : Config d n → ℝ := latticeReservoir δ a
  have hψM : Measurable ψ := latticeReservoir_measurable δ a haM haI
  have hψI : Integrable (fun X => ψ X^2) volume := (latticeReservoir_sq_integrable_and_norm_of_root
    (n := n) hδ a haM ha haI (q 0) (hqM 0) (hqI 0) (hW 0)).1
  have hψL := (memLp_two_iff_integrable_sq hψM.aestronglyMeasurable).mpr hψI
  have hEach (j : Fin (n+1)) (i : Fin (d+1)) :
      ∃ g : Config d n → ℝ, Measurable g ∧ Integrable (fun X => g X^2) volume ∧
        IsWeakDirectionalDerivative (μ := (volume : Measure (Config d n))) (latticeCoordinateDirection j i) ψ g ∧
        (∫ X, g X^2) ≤ latticeCoordinateEnergyBound n s a (q i) (q 0) := by
    let v := latticeCoordinateDirection j i
    let K := latticeCoordinateEnergyBound n s a (q i) (q 0)
    have hK : 0 ≤ K := latticeCoordinateEnergyBound_nonneg n s a (q i) (q 0)
    have hDiff (h : ℝ) (hh : 0 < h) : (∫ X, (ψ (X+h • v)-ψ X)^2) ≤ h^2*K :=
      latticeReservoir_coordinate_positive_shift_sq_le hδ a haM ha haI j i (q i) (q 0)
        (hqM i) (hqI i) (hW i) (hqM 0) (hqI 0) (hW 0) hh
    have hPair := compact_test_pairing_of_actual_positive_differences ψ hψM hψI v K hK
      (physicalConfiguration_translation_preserving (d := d) (n := n)) hDiff
    obtain ⟨g,hgM,hgI,hgW,hgK⟩ := weakDirectionalDerivative_of_bounded_test_pairing v ψ hψL
      (Real.sqrt K) (Real.sqrt_nonneg K) hPair
    rw [Real.sq_sqrt hK] at hgK
    exact ⟨g,hgM,hgI,hgW,hgK⟩
  choose g hgM hgI hgW hgK using hEach
  refine ⟨g, (fun j i => ⟨hgM j i,hgI j i,hgW j i⟩), ?_⟩
  exact total_weak_energy_le_localizedPureReservoirConstant hδ a q
    (fun j i => ∫ X, (g j i X)^2) hgK

theorem literal_localized_pure_spinless_reservoir {d n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : AxisCell d → ℝ) (haM : Measurable a) (ha : ∀ z, 0 ≤ a z)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (q : Fin (d+1) → Euc d → ℝ) (hqM : ∀ i, Measurable (q i))
    (hqI : ∀ i, Integrable (fun x => (q i x)^2) volume)
    (hW : ∀ i, IsWeakEuclidCoordDerivative i (a ∘ axisSplit d) (q i)) :
    ∃ psi : Config d n → ℝ, psi = latticeReservoir δ a ∧ Measurable psi ∧
      Integrable (fun X => (psi X)^2) volume ∧
      (∫ X, (psi X)^2) = (∫ z, a z^2 ∂(AxisCellVolume d))/(((n+1 : ℕ) : ℝ)) ∧
      (∀ X (σ : Equiv.Perm (Fin (n+1))), psi (X ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ)*psi X) ∧
      (∀ X, δ/2 < collisionDistance X → psi X = 0) ∧
      (∀ᵐ x : Euc d ∂volume, (((n+1 : ℕ) : ℝ) *
        (∫ y : Fin n → Euc d, (psi (Fin.cons x y))^2)) = a (axisSplit d x)^2) ∧
      ∃ g : Fin (n+1) → Fin (d+1) → Config d n → ℝ,
        (∀ j i, Measurable (g j i) ∧ Integrable (fun X => (g j i X)^2) volume ∧
          IsWeakDirectionalDerivative (μ := (volume : Measure (Config d n)))
            (latticeCoordinateDirection j i) psi (g j i)) ∧
        (∑ j, ∑ i, ∫ X, (g j i X)^2) ≤ localizedPureReservoirKineticConstant n d *
          actualRootKineticPlusLocalization δ a q := by
  have hNorm := latticeReservoir_sq_integrable_and_norm_of_root (n := n)
    hδ a haM ha haI (q 0) (hqM 0) (hqI 0) (hW 0)
  refine ⟨latticeReservoir δ a,rfl,latticeReservoir_measurable δ a haM haI,hNorm.1,hNorm.2,
    latticeReservoir_permute δ a,latticeReservoir_eq_zero_of_collisionDistance_gt hδ a,?_,?_⟩
  · exact latticeReservoir_exact_euclidean_density_of_input_weakDerivative (n := n)
      hδ a haM ha haI (q 0) (hqM 0) (hqI 0) (hW 0)
  · exact latticeReservoir_actual_weak_coordinate_kinetic hδ a haM ha haI q hqM hqI hW

end FermionicReservoir
