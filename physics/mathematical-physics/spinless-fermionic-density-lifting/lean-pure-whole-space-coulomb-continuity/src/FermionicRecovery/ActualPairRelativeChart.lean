import FermionicCompactness.ActualComplexPureCompactness
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Module

/-!
# A volume-exact relative-coordinate chart for the physical first pair

Two shear maps preserve product volume without a determinant assumption.
The transposition of the first two particles becomes sign reversal of
their relative position, with the midpoint and all other particles fixed.
The chart is continuous linear so a Cartesian weak derivative can later
be pulled back by smooth compact tests.
-/
open MeasureTheory Set Filter Function
namespace FermionicRecovery
set_option maxHeartbeats 850000

section GenericPair
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

noncomputable def relativePairCLE : (E × E) ≃L[ℝ] (E × E) :=
  ({ toFun := fun p => (p.1-p.2, p.2+(1/2:ℝ) • (p.1-p.2))
     invFun := fun p => (p.2+(1/2:ℝ) • p.1, p.2-(1/2:ℝ) • p.1)
     left_inv := by
       rintro ⟨x,y⟩
       apply Prod.ext <;> dsimp <;> module
     right_inv := by
       rintro ⟨r,c⟩
       apply Prod.ext <;> dsimp <;> module
     map_add' := by
       rintro ⟨x,y⟩ ⟨z,w⟩
       apply Prod.ext <;> dsimp <;> module
     map_smul' := by
       rintro v ⟨x,y⟩
       apply Prod.ext <;> dsimp <;> module } : (E × E) ≃ₗ[ℝ] (E × E)).toContinuousLinearEquiv

theorem relativePairCLE_apply (x y : E) :
    relativePairCLE E (x,y) = (x-y,y+(1/2:ℝ) • (x-y)) := rfl

theorem relativePairCLE_symm_apply (r c : E) :
    (relativePairCLE E).symm (r,c) = (c+(1/2:ℝ) • r,c-(1/2:ℝ) • r) := rfl

theorem relativePairCLE_swap (x y : E) :
    relativePairCLE E (y,x) = (-(relativePairCLE E (x,y)).1,(relativePairCLE E (x,y)).2) := by
  rw [relativePairCLE_apply,relativePairCLE_apply]
  apply Prod.ext <;> dsimp <;> module

theorem relativePairCLE_preserves_product (μ : Measure E) [SigmaFinite μ]
    [Measure.IsAddLeftInvariant μ] [Measure.IsAddRightInvariant μ] :
    MeasurePreserving (relativePairCLE E) (μ.prod μ) (μ.prod μ) := by
  let D := fun p : E × E => (p.1-p.2,p.2)
  let C := fun p : E × E => (p.1,p.2+(1/2:ℝ) • p.1)
  have hD : MeasurePreserving D (μ.prod μ) (μ.prod μ) := measurePreserving_sub_prod μ μ
  have hC : MeasurePreserving C (μ.prod μ) (μ.prod μ) := by
    exact (MeasurePreserving.id μ).skew_product
      (g := fun r y => y+(1/2:ℝ) • r)
      (measurable_snd.add (measurable_fst.const_smul _))
      (Eventually.of_forall (fun r => map_add_right_eq_self μ ((1/2:ℝ) • r)))
  exact hC.comp hD

end GenericPair

section PhysicalPair
open FermionicCompactness
variable (d n : ℕ)

/-- Split exactly the first two labels; the two products use the physical
Lebesgue volumes rather than an arbitrary ambient probability measure. -/
noncomputable def physicalFirstPairSplit :
    PhysicalConfig d (n+1) ≃ᵐ (PhysicalPoint d) × ((PhysicalPoint d) × (Fin n → PhysicalPoint d)) :=
  let X := PhysicalPoint d
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => X) 0).trans
    ((MeasurableEquiv.refl X).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0))

theorem physicalFirstPairSplit_preserving :
    MeasurePreserving (physicalFirstPairSplit d n)
      (volume : Measure (PhysicalConfig d (n+1)))
      ((volume : Measure (PhysicalPoint d)).prod
        ((volume : Measure (PhysicalPoint d)).prod (volume : Measure (Fin n → PhysicalPoint d)))) := by
  let μ := (volume : Measure (PhysicalPoint d))
  have h0 := measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) (0 : Fin (n+2))
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (0 : Fin (n+1))
  exact ((MeasurePreserving.id μ).prod h1).comp h0

theorem physicalFirstPairVol_relative :
    MeasurePreserving (fun p : (PhysicalPoint d × PhysicalPoint d) × (Fin n → PhysicalPoint d) =>
      (relativePairCLE (PhysicalPoint d) p.1,p.2))
      (((volume : Measure (PhysicalPoint d)).prod volume).prod (volume : Measure (Fin n → PhysicalPoint d)))
      (((volume : Measure (PhysicalPoint d)).prod volume).prod (volume : Measure (Fin n → PhysicalPoint d))) :=
  (relativePairCLE_preserves_product (PhysicalPoint d) volume).prod (MeasurePreserving.id volume)

theorem physicalFirstPairSplit_apply (X : PhysicalConfig d (n+1)) :
    physicalFirstPairSplit d n X = (X 0, X 1, fun j : Fin n => X j.succ.succ) := rfl

abbrev PairRelativeState :=
  (PhysicalPoint d × PhysicalPoint d) × (Fin n → PhysicalPoint d)

noncomputable def pairRelativeVolume : Measure (PairRelativeState d n) :=
  ((volume : Measure (PhysicalPoint d)).prod volume).prod volume

/-- Literal physical rearrangement and relative pair coordinates. -/
noncomputable def physicalPairRelative : PhysicalConfig d (n+1) ≃ᵐ PairRelativeState d n :=
  (physicalFirstPairSplit d n).trans
    (MeasurableEquiv.prodAssoc.symm.trans
      ((relativePairCLE (PhysicalPoint d)).toHomeomorph.toMeasurableEquiv.prodCongr
        (MeasurableEquiv.refl (Fin n → PhysicalPoint d))))

theorem physicalPairRelative_preserving :
    MeasurePreserving (physicalPairRelative d n) volume (pairRelativeVolume d n) := by
  let μ := (volume : Measure (PhysicalPoint d))
  let ν := (volume : Measure (Fin n → PhysicalPoint d))
  have hAssoc := (measurePreserving_prodAssoc μ μ ν).symm MeasurableEquiv.prodAssoc
  exact (physicalFirstPairVol_relative d n).comp (hAssoc.comp (physicalFirstPairSplit_preserving d n))

theorem physicalPairRelative_apply (X : PhysicalConfig d (n+1)) :
    physicalPairRelative d n X =
      (relativePairCLE (PhysicalPoint d) (X 0,X 1),fun j : Fin n => X j.succ.succ) := rfl

theorem physicalPairRelative_transposition (X : PhysicalConfig d (n+1)) :
    physicalPairRelative d n (X ∘ Equiv.swap 0 1) =
      ((-(physicalPairRelative d n X).1.1,(physicalPairRelative d n X).1.2),
        (physicalPairRelative d n X).2) := by
  rw [physicalPairRelative_apply d n (X ∘ Equiv.swap 0 1),physicalPairRelative_apply d n X]
  apply Prod.ext
  · change relativePairCLE (PhysicalPoint d) (X (Equiv.swap 0 1 0),X (Equiv.swap 0 1 1)) =
      (-(relativePairCLE (PhysicalPoint d) (X 0,X 1)).1,(relativePairCLE (PhysicalPoint d) (X 0,X 1)).2)
    rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact relativePairCLE_swap (PhysicalPoint d) (X 0) (X 1)
  · funext j
    have h0 : j.succ.succ ≠ (0 : Fin (n+2)) := by
      intro h
      have hV := congrArg Fin.val h
      change j.val+1+1 = 0 at hV
      omega
    have h1 : j.succ.succ ≠ (1 : Fin (n+2)) := by
      intro h
      have hV := congrArg Fin.val h
      change j.val+1+1 = 1 at hV
      omega
    change X (Equiv.swap 0 1 j.succ.succ) = X j.succ.succ
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]

/-- The actual antisymmetry of the wavefunction becomes oddness in the
full d-dimensional relative coordinate, not oddness in any single slice. -/
theorem physical_spinless_relative_first_pair_is_odd
    (ψ : PhysicalConfig d (n+1) → ℂ) (hA : complexSpinlessAntisymmetric ψ) :
    ∀ᵐ z ∂pairRelativeVolume d n,
      ψ ((physicalPairRelative d n).symm ((-z.1.1,z.1.2),z.2)) =
        -ψ ((physicalPairRelative d n).symm z) := by
  let T := physicalPairRelative d n
  let τ : Equiv.Perm (Fin (n+2)) := Equiv.swap 0 1
  have hP := (physicalPairRelative_preserving d n).symm T
  have h01 : (0 : Fin (n+2)) ≠ 1 := by
    intro h
    have hV := congrArg Fin.val h
    change 0 = 1 at hV
    omega
  have hSign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap h01
  filter_upwards [hP.quasiMeasurePreserving.ae (hA τ)] with z hZ
  have hTZ : T (T.symm z ∘ τ) = ((-z.1.1,z.1.2),z.2) := by
    have hBack : T (T.symm z) = z := T.apply_symm_apply z
    have hMove : T (T.symm z ∘ τ) =
        ((-(T (T.symm z)).1.1,(T (T.symm z)).1.2),(T (T.symm z)).2) :=
      physicalPairRelative_transposition d n (T.symm z)
    rw [hBack] at hMove
    exact hMove
  have hCoord : T.symm ((-z.1.1,z.1.2),z.2) = T.symm z ∘ τ :=
    T.injective (by simpa only [MeasurableEquiv.apply_symm_apply] using hTZ.symm)
  change ψ (T.symm z ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ)*ψ (T.symm z) at hZ
  change ψ (T.symm ((-z.1.1,z.1.2),z.2)) = -ψ (T.symm z)
  rw [hCoord,hZ,hSign]
  simp

end PhysicalPair
end FermionicRecovery
