import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
namespace NonMongeCoulomb

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Config := X × X × X

/-- Coordinate 0 is the central chart; 1,2 and 3,4 are the paired outer charts.
The charts are the measurable restrictions of the credited local diffeomorphisms. -/
structure Charts (S : Type*) [MeasurableSpace S] where
  site : Fin 5 → S → X
  embed : ∀ i, MeasurableEmbedding (site i)
  disj : ∀ i j, i ≠ j → Disjoint (range (site i)) (range (site j))

def f₁ : Config → X := Prod.fst
def f₂ : Config → X := fun q => q.2.1
def f₃ : Config → X := fun q => q.2.2

theorem mf₁ : Measurable f₁ := measurable_fst
theorem mf₂ : Measurable f₂ := measurable_fst.comp measurable_snd
theorem mf₃ : Measurable f₃ := measurable_snd.comp measurable_snd

variable {S : Type*} [MeasurableSpace S]

noncomputable def siteMeasure (C : Charts S) (μ : Measure S) (i : Fin 5) :
    Measure X := μ.map (C.site i)

noncomputable def target (C : Charts S) (μ : Measure S) : Measure X :=
  (1/12 : ℝ≥0∞) •
    (siteMeasure C μ 0 + siteMeasure C μ 0 + siteMeasure C μ 0 + siteMeasure C μ 0 +
     siteMeasure C μ 1 + siteMeasure C μ 1 + siteMeasure C μ 2 + siteMeasure C μ 2 +
     siteMeasure C μ 3 + siteMeasure C μ 3 + siteMeasure C μ 4 + siteMeasure C μ 4)

def pick (i j k : Fin 5) (C : Charts S) (x : S) : Config :=
  (C.site i x,C.site j x,C.site k x)

theorem pick_measurable (i j k : Fin 5) (C : Charts S) : Measurable (pick i j k C) :=
  (C.embed i).measurable.prodMk ((C.embed j).measurable.prodMk (C.embed k).measurable)

noncomputable def law (C : Charts S) (μ : Measure S) (i j k : Fin 5) : Measure Config :=
  μ.map (pick i j k C)

noncomputable def six (C : Charts S) (μ : Measure S) (i j : Fin 5) : Measure Config :=
  law C μ 0 i j + law C μ 0 j i + law C μ i 0 j + law C μ i j 0 +
    law C μ j 0 i + law C μ j i 0

noncomputable def optimalPlan (C : Charts S) (μ : Measure S) : Measure Config :=
  (1/12 : ℝ≥0∞) • (six C μ 1 2 + six C μ 3 4)

theorem map_law₁ (C : Charts S) (μ : Measure S) (i j k : Fin 5) :
    (law C μ i j k).map f₁ = siteMeasure C μ i :=
  Measure.map_map mf₁ (pick_measurable _ _ _ C)

theorem map_law₂ (C : Charts S) (μ : Measure S) (i j k : Fin 5) :
    (law C μ i j k).map f₂ = siteMeasure C μ j :=
  Measure.map_map mf₂ (pick_measurable _ _ _ C)

theorem map_law₃ (C : Charts S) (μ : Measure S) (i j k : Fin 5) :
    (law C μ i j k).map f₃ = siteMeasure C μ k :=
  Measure.map_map mf₃ (pick_measurable _ _ _ C)

theorem optimalPlan_marginal₁ (C : Charts S) (μ : Measure S) :
    (optimalPlan C μ).map f₁ = target C μ := by
  simp only [optimalPlan,target,six,Measure.map_smul,Measure.map_add _ _ mf₁,map_law₁]
  congr 1
  abel

theorem optimalPlan_marginal₂ (C : Charts S) (μ : Measure S) :
    (optimalPlan C μ).map f₂ = target C μ := by
  simp only [optimalPlan,target,six,Measure.map_smul,Measure.map_add _ _ mf₂,map_law₂]
  congr 1
  abel

theorem optimalPlan_marginal₃ (C : Charts S) (μ : Measure S) :
    (optimalPlan C μ).map f₃ = target C μ := by
  simp only [optimalPlan,target,six,Measure.map_smul,Measure.map_add _ _ mf₃,map_law₃]
  congr 1
  abel

theorem optimalPlan_probability (C : Charts S) (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (optimalPlan C μ) := by
  constructor
  have h (i j k : Fin 5) : law C μ i j k univ = 1 := by
    unfold law
    rw [Measure.map_apply (pick_measurable _ _ _ C) MeasurableSet.univ, preimage_univ]
    simp
  simp only [optimalPlan,six,Measure.smul_apply,Measure.add_apply,h,smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem target_probability (C : Charts S) (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (target C μ) := by
  constructor
  have h (i : Fin 5) : siteMeasure C μ i univ = 1 := by
    unfold siteMeasure
    rw [Measure.map_apply (C.embed i).measurable MeasurableSet.univ, preimage_univ]
    simp
  simp only [target,Measure.smul_apply,Measure.add_apply,h,smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

end NonMongeCoulomb
