import BaurFriedrichsHilbertForm
import FermionicCompactness.PhysicalPureL2Compactness
noncomputable section
open Real Set Filter MeasureTheory FermionicCompactness
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1500000

abbrev BaurConfig := PhysicalConfig 1 0

def baurOnePointCLE : BaurConfig≃L[ℝ] EuclideanSpace ℝ (Fin 2):=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ (EuclideanSpace ℝ (Fin 2))

def baurRellichCLE : BaurConfig≃L[ℝ] ℂ :=
  baurOnePointCLE.trans Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

def baurRellichME : BaurConfig≃ᵐ ℂ where
  toEquiv:=baurRellichCLE.toEquiv
  measurable_toFun:=baurRellichCLE.continuous.measurable
  measurable_invFun:=baurRellichCLE.symm.continuous.measurable

theorem baur_rellich_measure_preserving:MeasurePreserving baurRellichME volume volume := by
  have H:=volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin 2))
  have H':MeasurePreserving baurOnePointCLE volume volume:=H
  exact Complex.orthonormalBasisOneI.repr.symm.measurePreserving.comp H'

theorem baur_rellich_direction (p:PhysicalAxis 1 0):
    baurRellichCLE (FermionicReservoir.latticeCoordinateDirection p.1 p.2)=
      Complex.orthonormalBasisOneI p.2 := by
  have hp:p.1=0 := Fin.ext (by omega)
  change Complex.orthonormalBasisOneI.repr.symm (FermionicReservoir.latticeCoordinateDirection p.1 p.2 0)=_
  rw [hp,FermionicReservoir.latticeCoordinateDirection,Pi.single_eq_same,OrthonormalBasis.repr_symm_single]

theorem baur_rellich_direction_value (p:PhysicalAxis 1 0):
    baurRellichCLE (FermionicReservoir.latticeCoordinateDirection p.1 p.2)=
      if p.2=0 then 1 else Complex.I := by
  rw [baur_rellich_direction]
  generalize hi:p.2=i
  fin_cases i <;> simp [Complex.orthonormalBasisOneI,Complex.basisOneI]

theorem baur_rellich_coordinate_bound (X:BaurConfig) (j:Fin 1) (i:Fin 2):
    |X j i|≤‖baurRellichCLE X‖ := by
  have hj:j=0 := Subsingleton.elim _ _
  subst j
  change |X 0 i|≤‖Complex.orthonormalBasisOneI.repr.symm (X 0)‖
  rw [LinearIsometryEquiv.norm_map]
  exact PiLp.norm_apply_le (X 0) i

theorem baur_rellich_cube_support (R:ℝ) (X:BaurConfig)
    (h:‖baurRellichCLE X‖<R):X∈configurationCube 1 0 (-R) R := by
  rw [configurationCube_mem]
  intro j
  change X j∈(EuclideanSpace.measurableEquiv (Fin 2)) ⁻¹' univ.pi (fun _=>Ico (-R) R)
  intro i hi
  change -R≤X j i ∧ X j i<R
  have H:=baur_rellich_coordinate_bound X j i
  exact ⟨by linarith [neg_abs_le (X j i)],(le_abs_self _).trans_lt (H.trans_lt h)⟩

#print axioms baur_rellich_measure_preserving
#print axioms baur_rellich_direction_value
#print axioms baur_rellich_cube_support
end BaurAnnulus
