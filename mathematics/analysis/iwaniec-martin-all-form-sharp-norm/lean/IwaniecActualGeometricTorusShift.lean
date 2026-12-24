import IwaniecActualLpMeasureShift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! Actual period-one flat torus with product probability Haar measure,
and exact pullback by geometric translations. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace IwaniecMartin
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
variable {d : Type*} [Fintype d]
abbrev ActualTorus (d : Type*) := d→UnitAddCircle
def actualTorusHaar (d : Type*) [Fintype d] : Measure (ActualTorus d) :=
  Measure.pi (fun _ : d => (volume : Measure UnitAddCircle))
instance actualTorusHaar_prob : IsProbabilityMeasure (actualTorusHaar d) := by
  dsimp [actualTorusHaar]
  infer_instance

def actualTorusTranslation (y : ActualTorus d) : ActualTorus d≃ᵐActualTorus d :=
  MeasurableEquiv.addRight y

theorem actualTorusTranslation_preserving (y : ActualTorus d) :
    MeasurePreserving (actualTorusTranslation y) (actualTorusHaar d) (actualTorusHaar d) := by
  change MeasurePreserving (fun x : ActualTorus d=>fun j=>x j+y j) (Measure.pi fun _=>(volume:Measure UnitAddCircle)) (Measure.pi fun _=>(volume:Measure UnitAddCircle))
  exact measurePreserving_pi _ _ (fun j=>measurePreserving_add_right volume (y j))

theorem actualTorusTranslation_symm (y : ActualTorus d) :
    (actualTorusTranslation y).symm=actualTorusTranslation (-y) := by
  ext x j
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def actualTorusShift (y : ActualTorus d) :
    H2 (actualTorusHaar d) E≃ₗᵢ[ℝ]H2 (actualTorusHaar d) E :=
  actualPullIso _ (actualTorusTranslation y) (actualTorusTranslation_preserving y)

theorem actualTorusShift_rep (y : ActualTorus d) (z : H2 (actualTorusHaar d) E) :
    (actualTorusShift y z : ActualTorus d→E)=ᵐ[actualTorusHaar d] fun x=>z (x+y) :=
  actualPull_rep _ _ _ _

theorem actualTorusShift_inverse (y : ActualTorus d) (z : H2 (actualTorusHaar d) E) :
    (actualTorusShift y).symm z=actualTorusShift (-y) z := by
  unfold actualTorusShift
  rw [actualPullIso_symm]
  congr 1

theorem actualTorusShift_radius (y : ActualTorus d) (R : ℝ) (z : H2 (actualTorusHaar d) E)
    (hz : z∈pointRadius (actualTorusHaar d) R) :
    actualTorusShift y z∈pointRadius (actualTorusHaar d) R :=
  actualPull_radius_preserved _ _ _ _ _ hz

#print axioms IwaniecMartin.actualTorusTranslation_preserving
#print axioms IwaniecMartin.actualTorusShift_rep
#print axioms IwaniecMartin.actualTorusShift_inverse
#print axioms IwaniecMartin.actualTorusShift_radius
end IwaniecMartin
