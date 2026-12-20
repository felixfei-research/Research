import FermionicReservoir.LatticeConfigurationShiftEnergy

/-!
# Transfer of the actual signed state's shift estimate to every particle
A relabeling of the physical product measure preserves Lebesgue measure.
Antisymmetry multiplies both translated and untranslated values by the
same real sign, whose square is one. No extra estimate is assumed.
-/

open MeasureTheory Set
namespace FermionicReservoir

set_option maxHeartbeats 650000

variable {d n : ℕ}
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
private abbrev Config (d n : ℕ) := Fin (n+1) → Euc d

theorem physicalConfiguration_translation_preserving (w : Config d n) :
    MeasurePreserving (fun X : Config d n => X+w) volume volume := by
  exact measurePreserving_pi _ _ (fun j : Fin (n+1) =>
    measurePreserving_add_right (volume : Measure (Euc d)) (w j))

private noncomputable def particlePermutation (σ : Equiv.Perm (Fin (n+1))) :
    Config d n ≃ᵐ Config d n :=
  MeasurableEquiv.piCongrLeft (fun _ => Euc d) σ.symm

private theorem particlePermutation_apply (σ : Equiv.Perm (Fin (n+1))) (X : Config d n) :
    particlePermutation σ X = X ∘ σ := by
  funext j
  have h := MeasurableEquiv.piCongrLeft_apply_apply (σ.symm)
    (β := fun _ : Fin (n+1) => Euc d) X (σ j)
  simpa only [Equiv.symm_apply_apply, particlePermutation, Function.comp_apply] using h

private theorem particlePermutation_preserving (σ : Equiv.Perm (Fin (n+1))) :
    MeasurePreserving (particlePermutation (d := d) σ) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => Euc d) σ.symm

private theorem physicalParticleSwap_shift (j : Fin (n+1)) (i : Fin (d+1))
    (h : ℝ) (X : Config d n) :
    let σ := Equiv.swap 0 j
    (X+h • latticeCoordinateDirection j i) ∘ σ =
      (X ∘ σ)+h • latticeCoordinateDirection 0 i := by
  let σ := Equiv.swap 0 j
  change (X+h • latticeCoordinateDirection j i) ∘ σ = _
  have h0 : σ 0 = j := Equiv.swap_apply_left 0 j
  funext k
  change (X+h • latticeCoordinateDirection j i) (σ k) =
    (((X ∘ σ)+h • latticeCoordinateDirection (0 : Fin (n+1)) i) : Config d n) k
  rw [latticeCoordinateDirection_component, latticeCoordinateDirection_component]
  have hh : σ k = j ↔ k = 0 := by
    rw [← h0]
    exact σ.injective.eq_iff
  simp only [hh, Function.comp_apply]

private theorem latticeReservoir_particle_shift_integral_eq (δ : ℝ) (a : AxisCell d → ℝ)
    (j : Fin (n+1)) (i : Fin (d+1)) (h : ℝ) :
    (∫ X : Config d n, (latticeReservoir δ a (X+h • latticeCoordinateDirection j i) -
      latticeReservoir δ a X)^2) =
    ∫ X : Config d n, (latticeReservoir δ a (X+h • latticeCoordinateDirection 0 i) -
      latticeReservoir δ a X)^2 := by
  let σ := Equiv.swap 0 j
  let Φ : Config d n → ℝ := latticeReservoir δ a
  let E := particlePermutation (d := d) σ
  let G (k : Fin (n+1)) (X : Config d n) :=
    (Φ (X+h • latticeCoordinateDirection k i)-Φ X)^2
  have hE : MeasurePreserving E volume volume := particlePermutation_preserving (d := d) σ
  let sign : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hs : sign^2 = 1 := by
    change (((Equiv.Perm.sign σ : ℤ) : ℝ))^2 = 1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hS | hS <;> rw [hS] <;> norm_num
  have hPerm (X : Config d n) : E X = X ∘ σ := particlePermutation_apply σ X
  have hSign (X : Config d n) : Φ (X ∘ σ) = sign * Φ X :=
    latticeReservoir_permute δ a X σ
  have hG (X : Config d n) : G 0 (E X) = G j X := by
    have hShift : ((X ∘ σ)+h • latticeCoordinateDirection (0 : Fin (n+1)) i : Config d n) =
       (X+h • latticeCoordinateDirection j i) ∘ σ := (physicalParticleSwap_shift j i h X).symm
    unfold G
    rw [hPerm X, hShift, hSign, hSign, ← mul_sub, mul_pow, hs, one_mul]
  have hInt : (∫ X : Config d n, G j X) = ∫ X : Config d n, G 0 (E X) :=
    integral_congr_ae (Filter.Eventually.of_forall (fun X => (hG X).symm))
  exact hInt.trans (hE.integral_comp' (G 0))

theorem latticeReservoir_coordinate_positive_shift_sq_le {δ : ℝ} (hδ : 0 < δ)
    (a : AxisCell d → ℝ) (haM : Measurable a) (ha : ∀ z, 0 ≤ a z)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (j : Fin (n+1)) (i : Fin (d+1)) (q q₀ : Euc d → ℝ) (hq : Measurable q)
    (hqI : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative i (a ∘ axisSplit d) q)
    (hq₀ : Measurable q₀) (hq₀I : Integrable (fun x => q₀ x^2) volume)
    (hW₀ : IsWeakEuclidCoordDerivative (0 : Fin (d+1)) (a ∘ axisSplit d) q₀)
    {h : ℝ} (hh : 0 < h) :
    let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
    (∫ X : Config d n, (latticeReservoir δ a (X+h • latticeCoordinateDirection j i) -
      latticeReservoir δ a X)^2) ≤ h^2 * latticeCoordinateEnergyBound n s a q q₀ := by
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  have hFirst : (∫ X : Config d n, (latticeReservoir δ a
    (X+h • latticeCoordinateDirection 0 i)-latticeReservoir δ a X)^2) ≤
      h^2*latticeCoordinateEnergyBound n s a q q₀ :=
    latticeReservoir_first_coordinate_positive_shift_sq_le (n := n)
      hδ a haM ha haI i q q₀ hq hqI hW hq₀ hq₀I hW₀ hh
  exact (latticeReservoir_particle_shift_integral_eq δ a j i h).le.trans hFirst

end FermionicReservoir
