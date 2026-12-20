import FermionicRecovery.PhysicalPairWeakDerivatives
import FermionicRecovery.RelativeCubeTelescoping

/-!
# Actual relative coordinates and spectators in independent flat-volume blocks
The pairing chart is cast into a full relative tensor: the true first
pair difference coordinates and the unchanged midpoint/spectator axes.
The exact weak derivative transports to the selected single coordinate
of the relative block, not a supplied conditional model or proxy state.
-/
open MeasureTheory Filter Set Function
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1000000

variable (d n : ℕ)
abbrev RelativeTensor := (Fin (d+1) → ℝ) × (PhysicalAxis d n → ℝ)

private noncomputable def firstSpectatorRejoin :
    PhysicalPoint d × (Fin n → PhysicalPoint d) ≃ᵐ PhysicalConfig d n :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d) 0).symm

private theorem firstSpectatorRejoin_apply (y : PhysicalPoint d × (Fin n → PhysicalPoint d)) :
    firstSpectatorRejoin d n y = Fin.cons y.1 y.2 := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [firstSpectatorRejoin,MeasurableEquiv.piFinSuccAbove]

private theorem firstSpectatorRejoin_preserving :
    MeasurePreserving (firstSpectatorRejoin d n)
      ((volume : Measure (PhysicalPoint d)).prod (volume : Measure (Fin n → PhysicalPoint d))) volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d)
    (0 : Fin (n+1))).symm _

noncomputable def actualRelativeTensorChart :
    PairRelativeState d n ≃ᵐ RelativeTensor d n :=
  MeasurableEquiv.prodAssoc.trans ((EuclideanSpace.measurableEquiv (Fin (d+1))).prodCongr
    ((firstSpectatorRejoin d n).trans (cartesianConfiguration d n)))

theorem actualRelativeTensorChart_preserving :
    MeasurePreserving (actualRelativeTensorChart d n) (pairRelativeVolume d n)
      ((volume : Measure (Fin (d+1) → ℝ)).prod (volume : Measure (PhysicalAxis d n → ℝ))) := by
  let μ := (volume : Measure (PhysicalPoint d))
  let ν := (volume : Measure (Fin n → PhysicalPoint d))
  have hRel := EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))
  have hRest := (cartesianConfiguration_preserving d n).comp (firstSpectatorRejoin_preserving d n)
  exact (hRel.prod hRest).comp (measurePreserving_prodAssoc μ μ ν)

theorem actualRelativeTensorChart_fst (z : PairRelativeState d n) (j : Fin (d+1)) :
    (actualRelativeTensorChart d n z).1 j = z.1.1 j := rfl

theorem actualRelativeTensorChart_snd (z : PairRelativeState d n) (p : PhysicalAxis d n) :
    (actualRelativeTensorChart d n z).2 p = (Fin.cons z.1.2 z.2 : PhysicalConfig d n) p.1 p.2 := by
  change (firstSpectatorRejoin d n (z.1.2,z.2)) p.1 p.2 = _
  rw [firstSpectatorRejoin_apply]

noncomputable def actualRelativeTensorCLE :
    PairRelativeState d n ≃L[ℝ] RelativeTensor d n :=
  ({ toEquiv := (actualRelativeTensorChart d n).toEquiv
     map_add' := by
       intro X Y
       change actualRelativeTensorChart d n (X+Y) =
         actualRelativeTensorChart d n X+actualRelativeTensorChart d n Y
       apply Prod.ext
       · funext j
         simpa only [Prod.fst_add,Pi.add_apply,actualRelativeTensorChart_fst,PiLp.add_apply]
       · funext p
         simp only [Prod.snd_add,Pi.add_apply,actualRelativeTensorChart_snd,Prod.fst_add]
         refine Fin.cases ?_ (fun k => ?_) p.1 <;>
           simp only [Fin.cons_zero,Fin.cons_succ,Prod.fst_add,Prod.snd_add,PiLp.add_apply,Pi.add_apply]
     map_smul' := by
       intro c X
       change actualRelativeTensorChart d n (c • X) = c • actualRelativeTensorChart d n X
       apply Prod.ext
       · funext j
         simpa only [Prod.smul_fst,Pi.smul_apply,actualRelativeTensorChart_fst,PiLp.smul_apply]
       · funext p
         simp only [Prod.smul_snd,Pi.smul_apply,actualRelativeTensorChart_snd,Prod.smul_fst]
         refine Fin.cases ?_ (fun k => ?_) p.1 <;>
           simp only [Fin.cons_zero,Fin.cons_succ,Prod.smul_fst,Prod.smul_snd,PiLp.smul_apply,Pi.smul_apply] } :
    PairRelativeState d n ≃ₗ[ℝ] RelativeTensor d n).toContinuousLinearEquiv

theorem actualRelativeTensorCLE_apply (z : PairRelativeState d n) :
    actualRelativeTensorCLE d n z = actualRelativeTensorChart d n z := rfl

theorem actualRelativeTensorCLE_symm_apply (z : RelativeTensor d n) :
    (actualRelativeTensorCLE d n).symm z = (actualRelativeTensorChart d n).symm z := rfl

theorem actualRelativeTensor_direction (i : Fin (d+1)) :
    actualRelativeTensorCLE d n (relativeCoordinateAxis d n i) =
      (Pi.single i (1:ℝ),0) := by
  rw [actualRelativeTensorCLE_apply]
  apply Prod.ext
  · funext j
    by_cases h : j=i
    · subst j
      simp only [actualRelativeTensorChart_fst,relativeCoordinateAxis,EuclideanSpace.single_apply,
        if_true,Pi.single_eq_same]
    · simp only [actualRelativeTensorChart_fst,relativeCoordinateAxis,EuclideanSpace.single_apply,
        if_neg h,Pi.single_eq_of_ne h]
  · funext p
    simp only [actualRelativeTensorChart_snd,relativeCoordinateAxis,Pi.zero_apply]
    refine Fin.cases ?_ (fun k => ?_) p.1 <;>
      simp only [Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,PiLp.zero_apply]

noncomputable def flattenedPhysicalRelative (d n : ℕ) :
    PhysicalConfig d (n+1) ≃ᵐ RelativeTensor d n :=
  (physicalPairRelative d n).trans (actualRelativeTensorChart d n)

theorem flattenedPhysicalRelative_preserving :
    MeasurePreserving (flattenedPhysicalRelative d n) volume
      ((volume : Measure (Fin (d+1) → ℝ)).prod (volume : Measure (PhysicalAxis d n → ℝ))) :=
  (actualRelativeTensorChart_preserving d n).comp (physicalPairRelative_preserving d n)

theorem actual_flat_relative_coordinate_weak (i : Fin (d+1))
    (u a b : PhysicalConfig d (n+1) → ℝ)
    (hu : MemLp u 2 volume) (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    (hLeft : IsWeakDirectionalDerivative (μ := volume) (latticeCoordinateDirection 0 i) u a)
    (hRight : IsWeakDirectionalDerivative (μ := volume) (latticeCoordinateDirection 1 i) u b) :
    IsWeakDirectionalDerivative
      (μ := (volume : Measure (Fin (d+1) → ℝ)).prod (volume : Measure (PhysicalAxis d n → ℝ)))
      (Pi.single i (1:ℝ),0) (u ∘ (flattenedPhysicalRelative d n).symm)
      ((fun X => (1/2:ℝ)*(a X-b X)) ∘ (flattenedPhysicalRelative d n).symm) := by
  let T := actualRelativeTensorCLE d n
  have hT : MeasurePreserving T (pairRelativeVolume d n)
      ((volume : Measure (Fin (d+1) → ℝ)).prod (volume : Measure (PhysicalAxis d n → ℝ))) :=
    actualRelativeTensorChart_preserving d n
  have hW := actual_weak_particle_pair_to_relative_coordinate d n i u a b hu ha hb hLeft hRight
  simpa only [T,actualRelativeTensor_direction,actualRelativeTensorCLE_symm_apply,
    flattenedPhysicalRelative,MeasurableEquiv.trans_apply,Function.comp_apply]
    using transportWeakDerivativeCLE T hT _ _ _ hW

end FermionicRecovery
