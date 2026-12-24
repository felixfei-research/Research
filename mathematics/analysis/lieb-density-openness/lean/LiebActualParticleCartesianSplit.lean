import LiebActualCartesianDeterminantJets

/-! Actual particle insertion and real-coordinate insertion in the
full physical configuration measure. Both continuous product split
and the derivative of the actual inserted coordinate path are exact. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Z" => (Fin N→E)

def actualParticleSplit (i : Fin (N+1)) : (Z×E) ≃ᵐ X :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _=>E) i).symm

theorem actualParticleSplit_apply (i : Fin (N+1)) (z : Z) (x : E) :
    actualParticleSplit i (z,x)=i.insertNth x z := by
  rw [actualParticleSplit,MeasurableEquiv.trans_apply,MeasurableEquiv.piFinSuccAbove_symm_apply]
  rfl

theorem actualParticleSplit_symm_apply (i : Fin (N+1)) (x : X) :
    (actualParticleSplit i).symm x=(i.removeNth x,x i) := by
  unfold actualParticleSplit
  change Prod.swap (MeasurableEquiv.piFinSuccAbove (fun _=>E) i x)=_
  rw [MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv_symm_apply]
  rfl

theorem actualParticleSplit_continuous (i : Fin (N+1)) : Continuous (actualParticleSplit (d:=d) i) := by
  apply continuous_pi
  intro j
  by_cases he : j=i
  · subst j
    have heq (p : Z×E) : actualParticleSplit i p i=p.2 := by
      rcases p with ⟨z,x⟩
      rw [actualParticleSplit_apply,Fin.insertNth_apply_same]
    simpa only [heq] using (continuous_snd : Continuous (fun p : Z×E=>p.2))
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq he
    rw [←hk]
    have heq (p : Z×E) : actualParticleSplit i p (i.succAbove k)=p.1 k := by
      rcases p with ⟨z,x⟩
      rw [actualParticleSplit_apply,Fin.insertNth_apply_succAbove]
    simpa only [heq] using ((continuous_apply k).comp continuous_fst :
      Continuous (fun p : Z×E=>p.1 k))

theorem actualParticleSplit_symm_continuous (i : Fin (N+1)) : Continuous (actualParticleSplit (d:=d) i).symm := by
  have heq (x : X) := actualParticleSplit_symm_apply i x
  have h : Continuous (fun x : X=>(i.removeNth x,x i)) :=
    (continuous_pi fun k=>continuous_apply (i.succAbove k)).prodMk (continuous_apply i)
  convert h using 1

theorem actualParticleSplit_measure (i : Fin (N+1)) :
    MeasurePreserving (actualParticleSplit (d:=d) i) ((volume : Measure Z).prod (volume : Measure E)) (volume : Measure X) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _=>E) i
  have h : MeasurePreserving e (volume : Measure X) ((volume : Measure E).prod (volume : Measure Z)) :=
    volume_preserving_piFinSuccAbove (fun _=>E) i
  exact (h.symm e).comp (Measure.measurePreserving_swap (μ:=(volume : Measure Z)) (ν:=(volume : Measure E)))

def actualParticleCoordinateDirection (i : Fin (N+1)) (j : Fin (d+1)) : X :=
  Pi.single i (Pi.single j 1)

theorem actual_particle_coordinate_path_derivative (i : Fin (N+1)) (j : Fin (d+1))
    (Y : Z) (z : Fin d→ℝ) (t : ℝ) :
    HasDerivAt (fun s=>i.insertNth (j.insertNth s z) Y) (actualParticleCoordinateDirection i j) t := by
  apply hasDerivAt_pi.mpr
  intro k
  by_cases hk : k=i
  · subst k
    simp only [Fin.insertNth_apply_same,actualParticleCoordinateDirection,Pi.single_eq_same]
    apply hasDerivAt_pi.mpr
    intro l
    by_cases hl : l=j
    · subst l
      simp only [Fin.insertNth_apply_same,Pi.single_eq_same]
      exact hasDerivAt_id t
    · obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hl
      rw [←ha]
      simp only [Fin.insertNth_apply_succAbove,Pi.single_eq_of_ne (Fin.succAbove_ne _ _)]
      exact hasDerivAt_const t _
  · obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hk
    rw [←ha]
    simp only [Fin.insertNth_apply_succAbove,actualParticleCoordinateDirection,Pi.single_eq_of_ne (Fin.succAbove_ne _ _)]
    exact hasDerivAt_const t _

theorem actual_particle_smooth_test_line_derivative
    (i : Fin (N+1)) (j : Fin (d+1)) (φ : ActualScalarSmoothTest X)
    (Y : Z) (z : Fin d→ℝ) (t : ℝ) :
    HasDerivAt (fun s=>φ.value (i.insertNth (j.insertNth s z) Y))
      (fderiv ℝ φ.value (i.insertNth (j.insertNth t z) Y) (actualParticleCoordinateDirection i j)) t := by
  exact (φ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (actual_particle_coordinate_path_derivative i j Y z t)

#print axioms actualParticleSplit_continuous
#print axioms actualParticleSplit_symm_continuous
#print axioms actualParticleSplit_measure
#print axioms actual_particle_coordinate_path_derivative
#print axioms actual_particle_smooth_test_line_derivative
end LiebFiniteSpinSewing
