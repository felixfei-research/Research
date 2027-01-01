import RobinThinPhysicalRegion
import RobinThinDomain
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 800000
def thinPhysicalReflection (k : ℕ) : Point (k+3)≃ᵐPoint (k+3) :=
  (RobinCapsule.splitCoordinates (k+1)).trans ((axialReflection k).trans (RobinCapsule.splitCoordinates (k+1)).symm)
theorem thin_reflection_coordinates (k : ℕ) (z : Point (k+3)) :
    thinCoordinates k (thinPhysicalReflection k z)=axialReflection k (thinCoordinates k z) := by
  change RobinCapsule.splitCoordinates (k+1) ((RobinCapsule.splitCoordinates (k+1)).symm
    (axialReflection k (RobinCapsule.splitCoordinates (k+1) z)))=_
  rw [MeasurableEquiv.apply_symm_apply]
  rfl
theorem thin_reflection_first (k : ℕ) (z : Point (k+3)) : thinPhysicalReflection k z 0= -z 0 :=
  congrArg Prod.fst (thin_reflection_coordinates k z)
theorem thin_reflection_tail (k : ℕ) (z : Point (k+3)) (i : Fin (k+2)) :
    thinPhysicalReflection k z i.succ=z i.succ := by
  have H:=congrArg (fun p : ThinPoint k=>p.2 i) (thin_reflection_coordinates k z)
  change (thinPhysicalReflection k z) ((0:Fin (k+3)).succAbove i)=z ((0:Fin (k+3)).succAbove i) at H
  simpa only [Fin.succAbove_zero] using H
theorem thin_reflection_involutive (k : ℕ) (z : Point (k+3)) :
    thinPhysicalReflection k (thinPhysicalReflection k z)=z := by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp only [thin_reflection_first,neg_neg]
  · simp only [thin_reflection_tail]
theorem thin_reflection_mem (k : ℕ) (D ε : ℝ) (z : Point (k+3)) :
    thinPhysicalReflection k z∈thinPhysicalSet k D ε ↔ z∈thinPhysicalSet k D ε := by
  change thinCoordinates k (thinPhysicalReflection k z)∈thinCutCube k D ε ↔ thinCoordinates k z∈thinCutCube k D ε
  rw [thin_reflection_coordinates,axialReflection_apply]
  exact thinCutCube_axial_reflection k (D:=D) (ε:=ε) (thinCoordinates k z)
theorem thin_reflection_volume (k : ℕ) : MeasurePreserving (thinPhysicalReflection k) :=
  (RobinCapsule.splitCoordinates_preserves (k+1)).symm.comp ((axialReflection_volume k).comp (RobinCapsule.splitCoordinates_preserves (k+1)))
theorem thin_reflection_bulk (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) :
    MeasurePreserving (thinPhysicalReflection k) (BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier)
      (BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier) := by
  have H:= (thin_reflection_volume k).restrict_preimage
    (thinPhysicalRegion k D ε hD hε).open_carrier.measurableSet
  have he : (thinPhysicalReflection k) ⁻¹' (thinPhysicalRegion k D ε hD hε).carrier=(thinPhysicalRegion k D ε hD hε).carrier :=
    Set.ext fun z=>thin_reflection_mem k D ε z
  rw [he] at H
  exact H
def thinReflectionLinear (k : ℕ) : Point (k+3)→ₗ[ℝ]Point (k+3) where
  toFun:=thinPhysicalReflection k
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [thin_reflection_first,PiLp.add_apply,neg_add_rev,add_comm]
    · simp [thin_reflection_tail,PiLp.add_apply]
  map_smul' a x := by
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [thin_reflection_first,PiLp.smul_apply]
    · simp [thin_reflection_tail,PiLp.smul_apply]
def thinReflectionCLM (k : ℕ) : Point (k+3)→L[ℝ]Point (k+3) := (thinReflectionLinear k).toContinuousLinearMap
theorem thin_reflection_norm (k : ℕ) (z : Point (k+3)) : ‖thinReflectionCLM k z‖=‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖thinPhysicalReflection k z‖^2=_
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Fin.sum_univ_succ,thin_reflection_first,thin_reflection_tail,neg_sq]
#print axioms thin_reflection_coordinates
#print axioms thin_reflection_involutive
#print axioms thin_reflection_mem
#print axioms thin_reflection_volume
#print axioms thin_reflection_bulk
#print axioms thin_reflection_norm
end RobinFull
