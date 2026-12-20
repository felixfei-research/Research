import FermionicReservoir.EuclideanWeakTranslation
import FermionicReservoir.LatticeConfigurationShiftEnergy
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cartesian volume and actual configuration directions

The coordinate chart does not change the label of any particle or the
wavefunction. A direct comparison on measurable rectangles proves that the
map carries the actual configuration volume to Cartesian Lebesgue volume.
This avoids importing a compact Sobolev embedding or supplying a translation
estimate.
-/
open MeasureTheory Set
open scoped BigOperators
namespace FermionicCompactness

set_option maxHeartbeats 750000

abbrev PhysicalPoint (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
abbrev PhysicalConfig (d n : ℕ) := Fin (n+1) → PhysicalPoint d
abbrev PhysicalAxis (d n : ℕ) := Fin (n+1) × Fin (d+1)

noncomputable def cartesianConfiguration (d n : ℕ) :
    PhysicalConfig d n ≃ᵐ (PhysicalAxis d n → ℝ) where
  toEquiv := {
    toFun := fun X p => X p.1 p.2
    invFun := fun x j => (EuclideanSpace.measurableEquiv (Fin (d+1))).symm (fun i => x (j,i))
    left_inv := by
      intro X
      funext j
      apply PiLp.ext
      intro i
      rfl
    right_inv := by
      intro x
      funext p
      rfl }
  measurable_toFun := measurable_pi_lambda _ (fun p =>
    (measurable_pi_apply p.2).comp
      ((EuclideanSpace.measurableEquiv (Fin (d+1))).measurable.comp (measurable_pi_apply p.1)))
  measurable_invFun := measurable_pi_lambda _ (fun j =>
    (EuclideanSpace.measurableEquiv (Fin (d+1))).symm.measurable.comp
      (measurable_pi_lambda _ (fun i => measurable_pi_apply (j,i))))

theorem cartesianConfiguration_apply (X : PhysicalConfig d n) (p : PhysicalAxis d n) :
    cartesianConfiguration d n X p = X p.1 p.2 := rfl

theorem cartesianConfiguration_symm_apply (x : PhysicalAxis d n → ℝ)
    (j : Fin (n+1)) (i : Fin (d+1)) :
    (cartesianConfiguration d n).symm x j i = x (j,i) := rfl

theorem cartesianConfiguration_preserving (d n : ℕ) :
    MeasurePreserving (cartesianConfiguration d n)
      (volume : Measure (PhysicalConfig d n)) (volume : Measure (PhysicalAxis d n → ℝ)) := by
  let F := cartesianConfiguration d n
  refine ⟨F.measurable, ?_⟩
  change Measure.map F volume = Measure.pi (fun _ : PhysicalAxis d n => (volume : Measure ℝ))
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply F.measurable (MeasurableSet.univ_pi hS)]
  let T (j : Fin (n+1)) :=
    (EuclideanSpace.measurableEquiv (Fin (d+1))) ⁻¹' univ.pi (fun i => S (j,i))
  have hCart : F ⁻¹' univ.pi S = univ.pi T := by
    ext X
    simp only [F, T, mem_preimage, mem_univ_pi, cartesianConfiguration_apply]
    change (∀ p : PhysicalAxis d n, X p.1 p.2 ∈ S p) ↔
      (∀ j : Fin (n+1), ∀ i : Fin (d+1), X j i ∈ S (j,i))
    constructor
    · exact fun h j i => h (j,i)
    · exact fun h p => h p.1 p.2
  rw [hCart, volume_pi_pi]
  have hT (j : Fin (n+1)) : (volume : Measure (PhysicalPoint d)) (T j) =
      ∏ i : Fin (d+1), (volume : Measure ℝ) (S (j,i)) := by
    unfold T
    rw [(EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))).measure_preimage_equiv _,
      volume_pi_pi]
  simp_rw [hT]
  symm
  simpa only [Finset.univ_product_univ] using
    (Finset.prod_product' (Finset.univ : Finset (Fin (n+1)))
      (Finset.univ : Finset (Fin (d+1))) (fun j i => (volume : Measure ℝ) (S (j,i))))

-- Explicit positive dimension index for the already verified Euclidean weak-axis theorem.
def flattenedDim (d n : ℕ) : ℕ := n*d+n+d

def flattenedCoordinates (d n : ℕ) : PhysicalAxis d n ≃ Fin (flattenedDim d n+1) :=
  finProdFinEquiv.trans (finCongr (by unfold flattenedDim; ring))

noncomputable def euclideanConfiguration (d n : ℕ) :
    PhysicalConfig d n ≃ᵐ PhysicalPoint (flattenedDim d n) :=
  (cartesianConfiguration d n).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (flattenedDim d n+1) => ℝ)
      (flattenedCoordinates d n)).trans
      (EuclideanSpace.measurableEquiv (Fin (flattenedDim d n+1))).symm)

theorem euclideanConfiguration_preserving (d n : ℕ) :
    MeasurePreserving (euclideanConfiguration d n)
      (volume : Measure (PhysicalConfig d n)) (volume : Measure (PhysicalPoint (flattenedDim d n))) :=
  ((EuclideanSpace.volume_preserving_measurableEquiv (Fin (flattenedDim d n+1))).symm.comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (flattenedDim d n+1) => ℝ)
      (flattenedCoordinates d n))).comp
    (cartesianConfiguration_preserving d n)

theorem euclideanConfiguration_coord (X : PhysicalConfig d n) (p : PhysicalAxis d n) :
    euclideanConfiguration d n X (flattenedCoordinates d n p) = X p.1 p.2 := by
  unfold euclideanConfiguration
  simp only [MeasurableEquiv.trans_apply, EuclideanSpace.coe_measurableEquiv_symm,
    PiLp.toLp_apply, MeasurableEquiv.piCongrLeft_apply_apply, cartesianConfiguration_apply]

noncomputable def euclideanConfigurationCLE (d n : ℕ) :
    PhysicalConfig d n ≃L[ℝ] PhysicalPoint (flattenedDim d n) :=
  ({ toEquiv := (euclideanConfiguration d n).toEquiv
     map_add' := by
       intro X Y
       apply PiLp.ext
       intro i
       obtain ⟨p,rfl⟩ := (flattenedCoordinates d n).surjective i
       change euclideanConfiguration d n (X+Y) (flattenedCoordinates d n p) =
         (euclideanConfiguration d n X+euclideanConfiguration d n Y) (flattenedCoordinates d n p)
       simp only [PiLp.add_apply, euclideanConfiguration_coord, Pi.add_apply]
     map_smul' := by
       intro t X
       apply PiLp.ext
       intro i
       obtain ⟨p,rfl⟩ := (flattenedCoordinates d n).surjective i
       change euclideanConfiguration d n (t • X) (flattenedCoordinates d n p) =
         (t • euclideanConfiguration d n X) (flattenedCoordinates d n p)
       simp only [PiLp.smul_apply, euclideanConfiguration_coord, Pi.smul_apply] } :
      PhysicalConfig d n ≃ₗ[ℝ] PhysicalPoint (flattenedDim d n)).toContinuousLinearEquiv

theorem euclideanConfigurationCLE_apply (X : PhysicalConfig d n) :
    euclideanConfigurationCLE d n X = euclideanConfiguration d n X := rfl

theorem euclideanConfigurationCLE_basis (p : PhysicalAxis d n) :
    euclideanConfigurationCLE d n (FermionicReservoir.latticeCoordinateDirection p.1 p.2) =
      EuclideanSpace.single (flattenedCoordinates d n p) (1 : ℝ) := by
  classical
  apply PiLp.ext
  intro i
  obtain ⟨q,rfl⟩ := (flattenedCoordinates d n).surjective i
  rw [euclideanConfigurationCLE_apply, euclideanConfiguration_coord, EuclideanSpace.single_apply]
  by_cases hp : q = p
  · subst q
    simp [FermionicReservoir.latticeCoordinateDirection, EuclideanSpace.single_apply]
  · have hAxis : flattenedCoordinates d n p ≠ flattenedCoordinates d n q := fun h =>
      hp ((flattenedCoordinates d n).injective h).symm
    rcases p with ⟨j,k⟩
    rcases q with ⟨j',k'⟩
    by_cases hJ : j = j'
    · subst j'
      have hK : k ≠ k' := fun h => hp (by simp [h])
      simp [FermionicReservoir.latticeCoordinateDirection, EuclideanSpace.single_apply,
        hAxis.symm, hK.symm]
    · simp [FermionicReservoir.latticeCoordinateDirection, hAxis.symm, hJ, Ne.symm hJ]

end FermionicCompactness
