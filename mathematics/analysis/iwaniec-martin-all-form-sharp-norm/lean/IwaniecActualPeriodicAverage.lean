import IwaniecActualPeriodicConstraintShift
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Convex.Integral

/-! Actual Haar L² translation orbit is strongly continuous. Integration
against an arbitrary probability averaging kernel preserves both the
literal admissible class and the distributional exterior derivative
identity. No measurability of the orbit is postulated. -/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
local notation "μ" => actualTorusHaar d

theorem actualTorusTranslation_continuous_family :
    Continuous (actualTorusTranslateContinuous (d:=d)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.add continuous_fst

theorem actualTorusShift_continuous_orbit (v : H2 μ E) :
    Continuous (fun y : ActualTorus d=>actualTorusShift y v) := by
  have h := (continuous_const : Continuous (fun _ : ActualTorus d=>v)).compMeasurePreservingLp
      actualTorusTranslation_continuous_family
      (fun y : ActualTorus d=>actualTorusTranslation_preserving y)
      (by norm_num : (2:ℝ≥0∞)≠⊤)
  exact h

theorem actualTorusShift_integrable_orbit (ν : Measure (ActualTorus d)) [IsFiniteMeasure ν]
    (v : H2 μ E) : Integrable (fun y=>actualTorusShift y v) ν := by
  exact (actualTorusShift_continuous_orbit v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def actualPeriodicAverage (ν : Measure (ActualTorus d)) (v : H2 μ E) :
    H2 μ E :=
  ∫ y,actualTorusShift y v ∂ν

theorem actualPeriodicAverage_inner (ν : Measure (ActualTorus d)) [IsFiniteMeasure ν]
    (v w : H2 μ E) :
    ⟪w,actualPeriodicAverage ν v⟫=∫ y,⟪w,actualTorusShift y v⟫ ∂ν :=
  ((innerSL ℝ w).integral_comp_comm (actualTorusShift_integrable_orbit ν v)).symm

theorem actualPeriodicAverage_radius (ν : Measure (ActualTorus d)) [IsProbabilityMeasure ν]
    (R : ℝ) (z : H2 μ E) (hz : z∈pointRadius μ R) :
    actualPeriodicAverage ν z∈pointRadius μ R := by
  unfold actualPeriodicAverage
  exact Convex.integral_mem («μ»:=ν) (s:=pointRadius (E:=E) μ R)
    (pointRadius_convex μ R) (pointRadius_closed μ R)
    (Eventually.of_forall (fun y=>actualTorusShift_radius y R z hz))
    (actualTorusShift_integrable_orbit ν z)

theorem actualPeriodicAverage_admissible (A : d→E→L[ℝ]U) (a : E) (R : ℝ) (hR : 0≤R)
    (ν : Measure (ActualTorus d)) [IsProbabilityMeasure ν]
    (ζ : H2 μ U) (hζ : ζ∈actualPeriodicConstraint A a R) :
    actualPeriodicAverage ν ζ∈actualPeriodicConstraint A a R := by
  have hc : Convex ℝ (actualPeriodicConstraint (d:=d) A a R) := literal_convex_weak_constraint μ _ _ _ _
  have hcl : IsClosed (actualPeriodicConstraint (d:=d) A a R) := literal_closed_weak_constraint μ _ _ _ _ hR
  unfold actualPeriodicAverage
  exact Convex.integral_mem («μ»:=ν) (s:=actualPeriodicConstraint A a R) hc hcl
    (Eventually.of_forall (fun y=>actualPeriodicConstraint_shift A a R y ζ hζ))
    (actualTorusShift_integrable_orbit ν ζ)

theorem actualPeriodicAverage_exterior (A : d→E→L[ℝ]U) (a : E) (R : ℝ)
    (ν : Measure (ActualTorus d)) [IsProbabilityMeasure ν] (ζ : H2 μ U) (z : H2 μ E)
    (hζ : weakGaugePi μ (actualWeakTestAdjoint A) ζ=ζ) (hz : z∈pointRadius μ R)
    (h : ∀ φ,⟪actualWeakTestValue φ,z⟫=⟪actualWeakTestValue φ,actualConstantL2 a⟫+
      ⟪actualWeakTestAdjoint A φ,ζ⟫) :
    ∀ φ,⟪actualWeakTestValue φ,actualPeriodicAverage ν z⟫ =
      ⟪actualWeakTestValue φ,actualConstantL2 a⟫+
      ⟪actualWeakTestAdjoint A φ,actualPeriodicAverage ν ζ⟫ := by
  intro φ
  rw [actualPeriodicAverage_inner,actualPeriodicAverage_inner]
  have hpair (y : ActualTorus d) :
      ⟪actualWeakTestValue φ,actualTorusShift y z⟫=
      ⟪actualWeakTestValue φ,actualConstantL2 a⟫+⟪actualWeakTestAdjoint A φ,actualTorusShift y ζ⟫ := by
    rw [actualTorusShift_inner,actualWeakTestValue_translated,actualTorusShift_inner,
      actualWeakTestAdjoint_translated,h]
    have ha := actualTorusShift_inner y (actualWeakTestValue φ) (actualConstantL2 a)
    rw [actualConstantL2_shift,actualWeakTestValue_translated] at ha
    rw [←ha]
  simp_rw [hpair]
  have hI : Integrable (fun y=>⟪actualWeakTestAdjoint A φ,actualTorusShift y ζ⟫) ν :=
    (innerSL ℝ (actualWeakTestAdjoint A φ)).integrable_comp (actualTorusShift_integrable_orbit ν ζ)
  rw [integral_add (integrable_const _) hI]
  simp

#print axioms IwaniecMartin.actualTorusShift_continuous_orbit
#print axioms IwaniecMartin.actualTorusShift_integrable_orbit
#print axioms IwaniecMartin.actualPeriodicAverage_radius
#print axioms IwaniecMartin.actualPeriodicAverage_admissible
#print axioms IwaniecMartin.actualPeriodicAverage_exterior
end IwaniecMartin

