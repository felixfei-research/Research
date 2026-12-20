import FermionicRecovery.WeakRelativeTransport

/-!
# Genuine Cartesian derivatives along a physical relative coordinate
For r = x₁−x₂, c = (x₁+x₂)/2 the first-pair chart sends
½(e₁,i−e₂,i) to (e_i, 0) with every spectator coordinate fixed. Use
the actual two particle-coordinate weak test identities and the actual
preserving chart, then obtain the directional identity for the same
pulled-back state. This is not an assumed or kinetic-only surrogate.
-/
open MeasureTheory Set Filter Function
open scoped ContDiff
namespace FermionicRecovery
open FermionicCompactness
set_option maxHeartbeats 900000

variable (d n : ℕ)

noncomputable def physicalPairRelativeCLE :
    PhysicalConfig d (n+1) ≃L[ℝ] PairRelativeState d n :=
  ({ toEquiv := (physicalPairRelative d n).toEquiv
     map_add' := by
       intro X Y
       change physicalPairRelative d n (X+Y) = physicalPairRelative d n X+physicalPairRelative d n Y
       simp only [physicalPairRelative_apply,Pi.add_apply]
       apply Prod.ext
       · exact (relativePairCLE (PhysicalPoint d)).map_add (X 0,X 1) (Y 0,Y 1)
       · rfl
     map_smul' := by
       intro α X
       change physicalPairRelative d n (α • X) = α • physicalPairRelative d n X
       simp only [physicalPairRelative_apply,Pi.smul_apply]
       apply Prod.ext
       · exact (relativePairCLE (PhysicalPoint d)).map_smul α (X 0,X 1)
       · rfl } : PhysicalConfig d (n+1) ≃ₗ[ℝ] PairRelativeState d n).toContinuousLinearEquiv

theorem physicalPairRelativeCLE_apply (X : PhysicalConfig d (n+1)) :
    physicalPairRelativeCLE d n X = physicalPairRelative d n X := rfl

theorem physicalPairRelativeCLE_symm_apply (z : PairRelativeState d n) :
    (physicalPairRelativeCLE d n).symm z = (physicalPairRelative d n).symm z := rfl

noncomputable def physicalRelativeInputDir (i : Fin (d+1)) : PhysicalConfig d (n+1) :=
  (1/2:ℝ) • (FermionicReservoir.latticeCoordinateDirection 0 i -
    FermionicReservoir.latticeCoordinateDirection 1 i)

noncomputable def relativeCoordinateAxis (i : Fin (d+1)) : PairRelativeState d n :=
  ((EuclideanSpace.single i (1:ℝ),0),0)

private theorem relativePairCLE_half_difference (z : PhysicalPoint d) :
    relativePairCLE (PhysicalPoint d) ((1/2:ℝ) • z,-((1/2:ℝ) • z)) = (z,0) := by
  rw [relativePairCLE_apply]
  apply Prod.ext <;> dsimp <;> module

theorem physical_relative_input_direction_exact (i : Fin (d+1)) :
    physicalPairRelativeCLE d n (physicalRelativeInputDir d n i) = relativeCoordinateAxis d n i := by
  let z : PhysicalPoint d := EuclideanSpace.single i (1 : ℝ)
  let v := physicalRelativeInputDir d n i
  have h01 : (0 : Fin (n+2)) ≠ 1 := by
    intro h
    have hV := congrArg Fin.val h
    change 0 = 1 at hV
    omega
  have h0 : v 0 = (1/2:ℝ) • z := by
    simp [v,physicalRelativeInputDir,FermionicReservoir.latticeCoordinateDirection,h01,z]
  have h1 : v 1 = -((1/2:ℝ) • z) := by
    simp [v,physicalRelativeInputDir,FermionicReservoir.latticeCoordinateDirection,h01.symm,z]
  have hTail (j : Fin n) : v j.succ.succ = 0 := by
    have h0' : j.succ.succ ≠ (0 : Fin (n+2)) := by
      intro h
      have hV := congrArg Fin.val h
      change j.val+1+1 = 0 at hV
      omega
    have h1' : j.succ.succ ≠ (1 : Fin (n+2)) := by
      intro h
      have hV := congrArg Fin.val h
      change j.val+1+1 = 1 at hV
      omega
    simp [v,physicalRelativeInputDir,FermionicReservoir.latticeCoordinateDirection,h0',h1']
  change physicalPairRelativeCLE d n v = ((z,0),0)
  rw [physicalPairRelativeCLE_apply,physicalPairRelative_apply,h0,h1,relativePairCLE_half_difference]
  exact Prod.ext rfl (funext hTail)

theorem actual_weak_particle_pair_to_relative_coordinate
    (i : Fin (d+1)) (u a b : PhysicalConfig d (n+1) → ℝ)
    (hu : MemLp u 2 volume) (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    (hLeft : FermionicReservoir.IsWeakDirectionalDerivative (μ := volume)
      (FermionicReservoir.latticeCoordinateDirection 0 i) u a)
    (hRight : FermionicReservoir.IsWeakDirectionalDerivative (μ := volume)
      (FermionicReservoir.latticeCoordinateDirection 1 i) u b) :
    FermionicReservoir.IsWeakDirectionalDerivative (μ := pairRelativeVolume d n)
      (relativeCoordinateAxis d n i) (u ∘ (physicalPairRelative d n).symm)
      ((fun X => (1/2:ℝ)*(a X-b X)) ∘ (physicalPairRelative d n).symm) := by
  let T := physicalPairRelativeCLE d n
  have hW : FermionicReservoir.IsWeakDirectionalDerivative (μ := volume)
      (physicalRelativeInputDir d n i) u (fun X => (1/2:ℝ)*(a X-b X)) :=
    weakDerivative_smul_sub u a b hu ha hb _ _ _ hLeft hRight
  have hT : MeasurePreserving T volume (pairRelativeVolume d n) := physicalPairRelative_preserving d n
  simpa only [T,physical_relative_input_direction_exact,physicalPairRelativeCLE_symm_apply,
    Function.comp_apply] using transportWeakDerivativeCLE T hT _ _ _ hW

end FermionicRecovery
