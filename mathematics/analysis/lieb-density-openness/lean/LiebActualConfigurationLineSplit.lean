import LiebActualPhysicalChamberGluing

/-! The full physical configuration is exactly a product of the
remaining particle/Cartesian coordinates and the selected real
coordinate. No fictitious scalar measure space is used. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "Z" => (Fin d→ℝ)
local notation "Q" => (Y×Z)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualConfigurationLineSplit (i : I) : Q×ℝ ≃ᵐ X :=
  MeasurableEquiv.prodAssoc.trans (((MeasurableEquiv.refl Y).prodCongr
    (actualRetainedCoordinateSplit i.2)).trans (actualParticleSplit (d:=d) i.1))

theorem actual_configuration_line_split_apply (i : I) (q : Q) (t : ℝ) :
    actualConfigurationLineSplit i (q,t)=i.1.insertNth (i.2.insertNth t q.2) q.1 := by
  change actualParticleSplit i.1 (q.1,actualRetainedCoordinateSplit i.2 (q.2,t))=_
  rw [actualParticleSplit_apply,actualRetainedCoordinateSplit_apply]

theorem actual_configuration_line_split_continuous (i : I) : Continuous (actualConfigurationLineSplit i) := by
  change Continuous (fun p : Q×ℝ=>actualParticleSplit i.1 (p.1.1,actualRetainedCoordinateSplit i.2 (p.1.2,p.2)))
  exact (actualParticleSplit_continuous i.1).comp ((continuous_fst.comp continuous_fst).prodMk
    ((actualRetainedCoordinateSplit_continuous i.2).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

theorem actual_configuration_line_split_symm_continuous (i : I) : Continuous (actualConfigurationLineSplit i).symm := by
  change Continuous (fun x : X=>((((actualParticleSplit i.1).symm x).1,
    ((actualRetainedCoordinateSplit i.2).symm ((actualParticleSplit i.1).symm x).2).1),
    ((actualRetainedCoordinateSplit i.2).symm ((actualParticleSplit i.1).symm x).2).2))
  have hP := actualParticleSplit_symm_continuous (d:=d) i.1
  have hC := (actualRetainedCoordinateSplit_symm_continuous i.2).comp (continuous_snd.comp hP)
  exact ((continuous_fst.comp hP).prodMk (continuous_fst.comp hC)).prodMk (continuous_snd.comp hC)

theorem actual_configuration_line_split_measure (i : I) :
    MeasurePreserving (actualConfigurationLineSplit i) ((volume : Measure Q).prod (volume : Measure ℝ)) (volume : Measure X) := by
  exact (actualParticleSplit_measure (d:=d) i.1).comp (((MeasurePreserving.id (volume : Measure Y)).prod
    (actualRetainedCoordinateSplit_measure i.2)).comp
    (measurePreserving_prodAssoc (volume : Measure Y) (volume : Measure Z) (volume : Measure ℝ)))

#print axioms actual_configuration_line_split_apply
#print axioms actual_configuration_line_split_continuous
#print axioms actual_configuration_line_split_symm_continuous
#print axioms actual_configuration_line_split_measure
end LiebFiniteSpinSewing
