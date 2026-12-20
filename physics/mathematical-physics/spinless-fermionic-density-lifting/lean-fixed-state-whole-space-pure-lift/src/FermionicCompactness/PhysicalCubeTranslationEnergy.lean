import FermionicCompactness.ConcreteConfigurationBoxes
import FermionicCompactness.PhysicalWeakCoordinateShifts

/-!
# All actual displacements in a physical cube

A telescoping estimate over the actual Cartesian shifts proves integrated
squared displacement control from the same physical weak-derivative
energies. In particular the result is not a gridwise kinetic hypothesis.
-/
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace FermionicCompactness
set_option maxHeartbeats 850000

variable {d n : ℕ}

noncomputable def configurationIncrement (u : PhysicalConfig d n → ℝ) (w x : PhysicalConfig d n) : ℝ :=
  u (x+w)-u x

theorem configurationIncrement_sq_integrable
    (u : PhysicalConfig d n → ℝ) (hu : Measurable u)
    (hI : Integrable (fun x => u x^2) volume) (w : PhysicalConfig d n) :
    Integrable (fun x => (configurationIncrement u w x)^2) volume := by
  let P := FermionicReservoir.physicalConfiguration_translation_preserving w
  have hU := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hI
  have hTU : MemLp (fun x => u (x+w)) 2 volume := hU.comp_measurePreserving P
  exact (memLp_two_iff_integrable_sq (hTU.sub hU).aestronglyMeasurable).mp (hTU.sub hU)

private theorem telescoping_integrated_square_bound {K : Type*}
    (u : PhysicalConfig d n → ℝ) (hu : Measurable u)
    (hI : Integrable (fun x => u x^2) volume)
    (s : Finset K) (v : K → PhysicalConfig d n) :
    (∫ x, (configurationIncrement u (∑ k ∈ s, v k) x)^2) ≤
      (s.card : ℝ) * ∑ k ∈ s, ∫ x, (configurationIncrement u (v k) x)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [configurationIncrement]
  | @insert j s hjs ih =>
    by_cases he : s = ∅
    · subst s
      simp
    have hm : 0 < (s.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
    let m : ℝ := s.card
    let z := ∑ k ∈ s, v k
    let U (x : PhysicalConfig d n) := configurationIncrement u (v j) (x+z)
    let W := configurationIncrement u z
    let F := configurationIncrement u (v j+z)
    have hD (x : PhysicalConfig d n) : F x = U x+W x := by
      have heq : x+(v j+z) = x+z+v j := by abel
      simp only [F, U, W, configurationIncrement, heq]; ring
    have hPt (x : PhysicalConfig d n) : m*(F x)^2 ≤ (m+1)*(m*(U x)^2+(W x)^2) := by
      rw [hD x]
      nlinarith only [sq_nonneg (m*U x-W x)]
    have hU₂ : Integrable (fun x => (U x)^2) volume :=
      (FermionicReservoir.physicalConfiguration_translation_preserving z).integrable_comp_of_integrable
        (configurationIncrement_sq_integrable u hu hI (v j))
    have hW₂ : Integrable (fun x => (W x)^2) volume :=
      configurationIncrement_sq_integrable u hu hI z
    have hF₂ : Integrable (fun x => (F x)^2) volume :=
      configurationIncrement_sq_integrable u hu hI (v j+z)
    have hB :
        (∫ x, m*(F x)^2) ≤ ∫ x, (m+1)*(m*(U x)^2+(W x)^2) :=
      integral_mono (hF₂.const_mul m) (((hU₂.const_mul m).add hW₂).const_mul (m+1)) hPt
    rw [integral_const_mul, integral_const_mul, integral_add (hU₂.const_mul m) hW₂,
      integral_const_mul] at hB
    have hShift : (∫ x, (U x)^2) = ∫ x, (configurationIncrement u (v j) x)^2 :=
      (FermionicReservoir.physicalConfiguration_translation_preserving z).integral_comp
        (MeasurableEquiv.addRight z).measurableEmbedding (fun x => (configurationIncrement u (v j) x)^2)
    rw [hShift] at hB
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, Finset.card_insert_of_notMem hjs, Nat.cast_add,
      Nat.cast_one]
    change (∫ x, (F x)^2) ≤ (m+1) * ((∫ x, (configurationIncrement u (v j) x)^2) +
      ∑ k ∈ s, ∫ x, (configurationIncrement u (v k) x)^2)
    have hL := hB.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left ih (m*(∫ x, (configurationIncrement u (v j) x)^2)))
      (by linarith : 0 ≤ m+1))
    apply (mul_le_mul_iff_right₀ hm).mp
    convert hL using 1 <;> ring

theorem physical_axis_expansion (w : PhysicalConfig d n) :
    (∑ p : PhysicalAxis d n, w p.1 p.2 • FermionicReservoir.latticeCoordinateDirection p.1 p.2) = w := by
  classical
  let E := euclideanConfigurationCLE d n
  let f := flattenedCoordinates d n
  let X := E w
  let b := EuclideanSpace.basisFun (Fin (flattenedDim d n+1)) ℝ
  apply E.injective
  rw [map_sum]
  have hTerm (p : PhysicalAxis d n) : E (w p.1 p.2 • FermionicReservoir.latticeCoordinateDirection p.1 p.2) =
      (b.repr X (f p)) • b (f p) := by
    rw [map_smul, euclideanConfigurationCLE_basis p]
    have hc : X (f p) = w p.1 p.2 := by
      change euclideanConfigurationCLE d n w (flattenedCoordinates d n p) = _
      rw [euclideanConfigurationCLE_apply, euclideanConfiguration_coord]
    simp only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, hc, f]
  simp_rw [hTerm]
  rw [f.sum_comp (fun i => b.repr X i • b i)]
  exact b.sum_repr X

theorem configuration_cube_increment_from_actual_weak
    (u : PhysicalConfig d n → ℝ) (hu : Measurable u)
    (hI : Integrable (fun x => u x^2) volume)
    (g : PhysicalAxis d n → PhysicalConfig d n → ℝ)
    (hg : ∀ p, Measurable (g p) ∧ Integrable (fun x => g p x^2) volume ∧
      FermionicReservoir.IsWeakDirectionalDerivative (μ := volume)
        (FermionicReservoir.latticeCoordinateDirection p.1 p.2) u (g p))
    {s : ℝ} (hs : 0 < s) {w : PhysicalConfig d n} (hw : w ∈ configurationCube d n (-s) s) :
    (∫ x, (configurationIncrement u w x)^2) ≤
      (Fintype.card (PhysicalAxis d n) : ℝ) * s^2 * ∑ p, ∫ x, g p x^2 := by
  let v (p : PhysicalAxis d n) := w p.1 p.2 • FermionicReservoir.latticeCoordinateDirection p.1 p.2
  have hv : (∑ p, v p) = w := physical_axis_expansion w
  have hEq (p : PhysicalAxis d n) : (∫ x, (configurationIncrement u (v p) x)^2) ≤
      (w p.1 p.2)^2*∫ x, g p x^2 :=
    physical_coordinate_shift_from_actual_weak p u (g p) hu (hg p).1 hI (hg p).2.1 (hg p).2.2 (w p.1 p.2)
  have hB (p : PhysicalAxis d n) : (∫ x, (configurationIncrement u (v p) x)^2) ≤
      s^2*∫ x, g p x^2 := by
    have hm : w p.1 p.2 ∈ Ico (-s) s := mem_univ_pi.mp hw p
    have hAbs : |w p.1 p.2| ≤ s := abs_le.mpr ⟨hm.1,hm.2.le⟩
    have hsquare : (w p.1 p.2)^2 ≤ s^2 := by
      have hs' : 0 ≤ |w p.1 p.2| := abs_nonneg _
      nlinarith only [mul_nonneg (sub_nonneg.mpr hAbs) (add_nonneg hs.le hs'), sq_abs (w p.1 p.2)]
    exact (hEq p).trans (mul_le_mul_of_nonneg_right hsquare (integral_nonneg fun _ => sq_nonneg _))
  calc
    _ ≤ (Fintype.card (PhysicalAxis d n) : ℝ) * ∑ p, ∫ x, (configurationIncrement u (v p) x)^2 := by
      simpa only [hv, Finset.card_univ] using telescoping_integrated_square_bound u hu hI Finset.univ v
    _ ≤ (Fintype.card (PhysicalAxis d n) : ℝ) * ∑ p, s^2*∫ x, g p x^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hB p) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

end FermionicCompactness
