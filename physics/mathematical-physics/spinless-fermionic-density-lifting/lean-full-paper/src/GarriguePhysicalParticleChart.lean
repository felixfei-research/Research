import GarrigueCartesianOperatorNorm
import LiebActualParticleCartesianSplit

noncomputable section
open scoped ENNReal NNReal BigOperators
open MeasureTheory Measure Set
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)

theorem actualParticleSplit_apply_general (i:Fin (N+1)) (p:Y×E) :
    actualParticleSplit i p=i.insertNth p.2 p.1 := by rcases p with ⟨z,x⟩; exact actualParticleSplit_apply i z x

def physicalParticleCLE (i:Fin (N+1)) : (Y×E) ≃L[ℝ] X :=
  ({ toEquiv := (actualParticleSplit (d:=d) i).toEquiv
     map_add' := by
       intro x y
       ext j k
       by_cases h:j=i
       · subst j; simp [actualParticleSplit_apply_general]
       · obtain ⟨l,hl⟩:=Fin.exists_succAbove_eq h
         rw [←hl]; simp [actualParticleSplit_apply_general]
     map_smul' := by
       intro a x
       ext j k
       by_cases h:j=i
       · subst j; simp [actualParticleSplit_apply_general]
       · obtain ⟨l,hl⟩:=Fin.exists_succAbove_eq h
         rw [←hl]; simp [actualParticleSplit_apply_general] } : (Y×E) ≃ₗ[ℝ] X).toContinuousLinearEquiv

theorem physicalParticleCLE_apply (i:Fin (N+1)) (z:Y×E) :
    physicalParticleCLE (d:=d) i z = i.insertNth z.2 z.1 := actualParticleSplit_apply i _ _

theorem physicalParticleCLE_preserving (i:Fin (N+1)) :
    MeasurePreserving (physicalParticleCLE (d:=d) i) (volume.prod volume) volume :=
  actualParticleSplit_measure i

theorem physicalParticleCLE_insert_direction (i:Fin (N+1)) (j:Fin (d+1)) :
    physicalParticleCLE (d:=d) i (0,Pi.single j 1) = actualParticleCoordinateDirection i j := by
  ext k l
  by_cases h:k=i
  · subst k; simp [physicalParticleCLE_apply,actualParticleCoordinateDirection]
  · obtain ⟨b,hb⟩:=Fin.exists_succAbove_eq h
    rw [←hb]; simp [physicalParticleCLE_apply,actualParticleCoordinateDirection,Fin.succAbove_ne]

theorem physicalParticleCLE_spectator (i j:Fin (N+1)) (hij:j≠i) :
    ∃ k:Fin N, ∀ z:Y×E, physicalParticleCLE (d:=d) i z j = z.1 k := by
  obtain ⟨k,hk⟩:=Fin.exists_succAbove_eq hij
  refine ⟨k,?_⟩
  intro z
  rw [←hk,physicalParticleCLE_apply,Fin.insertNth_apply_succAbove]

#print axioms physicalParticleCLE_apply
#print axioms physicalParticleCLE_preserving
#print axioms physicalParticleCLE_insert_direction
#print axioms physicalParticleCLE_spectator
end GarrigueFull
