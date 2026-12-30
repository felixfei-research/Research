import IwaniecActualHodgeLpSharpBelowTwo
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal BigOperators
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I

def actualDegreeProjectionLinear (k:ℕ) : W→ₗ[ℂ]W where
  toFun z:=WithLp.toLp 2 (fun S=>if S.card=k then z S else 0)
  map_add' z w:=by
    apply PiLp.ext
    intro S
    change (if S.card=k then z S+w S else 0)=(if S.card=k then z S else 0)+(if S.card=k then w S else 0)
    split_ifs <;> simp
  map_smul' c z:=by
    apply PiLp.ext
    intro S
    change (if S.card=k then c*(z S) else 0)=c*(if S.card=k then z S else 0)
    split_ifs <;> simp

def actualDegreeProjection (k:ℕ) : W→L[ℂ]W := (actualDegreeProjectionLinear k).toContinuousLinearMap

theorem actual_degree_projection_apply (k:ℕ) (z:W) (S:Finset I) :
    actualDegreeProjection k z S=(if S.card=k then z S else 0) := rfl

theorem actual_degree_projection_range (k:ℕ) (z:W) :
    ActualComplexExteriorDegree k (actualDegreeProjection k z) := by
  intro S hS
  rw [actual_degree_projection_apply,if_neg hS]

theorem actual_degree_projection_fixed (k:ℕ) (z:W) :
    actualDegreeProjection k z=z ↔ ActualComplexExteriorDegree k z := by
  constructor
  · intro h
    rw [←h]
    exact actual_degree_projection_range k z
  · intro h
    apply PiLp.ext
    intro S
    rw [actual_degree_projection_apply]
    split_ifs with hs
    · rfl
    · exact (h S hs).symm

theorem actual_degree_projection_norm_le (k:ℕ) (z:W) : ‖actualDegreeProjection k z‖≤‖z‖ := by
  have h := EuclideanSpace.norm_sq_eq (actualDegreeProjection k z)
  have h' := EuclideanSpace.norm_sq_eq z
  have hsq:‖actualDegreeProjection k z‖^2≤‖z‖^2 := by
    rw [h,h']
    apply Finset.sum_le_sum
    intro S _
    by_cases hs:S.card=k
    · simp [actual_degree_projection_apply,hs]
    · simp [actual_degree_projection_apply,hs]
  nlinarith [norm_nonneg (actualDegreeProjection k z),norm_nonneg z]

#print axioms IwaniecMartin.actualDegreeProjection
#print axioms IwaniecMartin.actual_degree_projection_apply
#print axioms IwaniecMartin.actual_degree_projection_range
#print axioms IwaniecMartin.actual_degree_projection_fixed
#print axioms IwaniecMartin.actual_degree_projection_norm_le
end IwaniecMartin
