import CriticalRange.ActualContinuousPathBorel
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Genuine finite-grid law to continuous-path law transfer. The
hypothesis is equality on every actual finite grid restriction, not
equality of the full stochastic paths or of their Hausdorff masses.
Projective uniqueness and the actual dense measurable embedding are
used explicitly. Source-only. -/

open Set Filter MeasureTheory

namespace CriticalRange
noncomputable section

variable {T X Ω Ω' : Type*}
variable [MetricSpace T] [MetricSpace X]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable [MeasurableSpace C(T,X)] [BorelSpace C(T,X)]

/-- The literal finite restriction of a path to a finite subset of the
chosen dense grid. -/
def finiteDensePathEval (D : Set T) (I : Finset D) (f : C(T,X)) : I → X :=
  fun t => f ((t:D):T)

theorem finite_dense_path_eval_measurable (D : Set T) (I : Finset D) :
    Measurable (finiteDensePathEval (X := X) D I) :=
  measurable_pi_lambda _ fun t => (continuous_eval_const ((t:D):T)).measurable

variable [CompactSpace T] [SecondCountableTopology T]
variable [CompleteSpace X] [SecondCountableTopology X]

/-- Finite-grid equality identifies the law on the actual continuous
path space because the countable full grid is projective and its
evaluation map is a measurable embedding. -/
theorem continuous_path_laws_eq_of_finite_dense_restrictions
    (D : Set T) (hDc : D.Countable) (hDd : Dense D)
    (μ ν : Measure C(T,X)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : ∀ I : Finset D, μ.map (finiteDensePathEval D I) =
      ν.map (finiteDensePathEval D I)) :
    μ = ν := by
  letI : Countable D := hDc.to_subtype
  let e : C(T,X) → (D → X) := densePathEvaluations D
  have he : MeasurableEmbedding e := dense_path_evaluations_measurableEmbedding D hDc hDd
  have hR (I : Finset D) : Measurable (I.restrict : (D → X) → (I → X)) :=
    measurable_pi_lambda _ fun t => measurable_pi_apply (t:D)
  let G (I : Finset D) : Measure (I → X) := (μ.map e).map I.restrict
  letI : IsProbabilityMeasure (μ.map e) := Measure.isProbabilityMeasure_map he.measurable.aemeasurable
  letI (I : Finset D) : IsProbabilityMeasure (G I) :=
    Measure.isProbabilityMeasure_map ((hR I).aemeasurable)
  have hProjμ : IsProjectiveLimit (μ.map e) G := fun _ => rfl
  have hProjν : IsProjectiveLimit (ν.map e) G := by
    intro I
    change (ν.map e).map (I.restrict : (D → X) → (I → X)) =
      (μ.map e).map (I.restrict : (D → X) → (I → X))
    simp only [Measure.map_map (hR I) he.measurable]
    exact (hfin I).symm
  haveI (I : Finset D) : IsFiniteMeasure (G I) := inferInstance
  have hG : μ.map e = ν.map e := hProjμ.unique hProjν
  apply Measure.ext
  intro S hS
  have hES : MeasurableSet (e '' S) := he.measurableSet_image.2 hS
  have h := congrArg (fun m : Measure (D → X) => m (e '' S)) hG
  simpa only [Measure.map_apply he.measurable hES, preimage_image_eq S he.injective] using h

/-- Actual almost-everywhere measurable sample paths on possibly
different probability spaces have equal path laws once their actual
finite evaluations on a dense grid match. -/
theorem actual_continuous_path_law_eq_of_finite_dense_restrictions
    (D : Set T) (hDc : D.Countable) (hDd : Dense D)
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : Ω → C(T,X)) (G : Ω' → C(T,X)) (hF : AEMeasurable F P) (hG : AEMeasurable G Q)
    (hfin : ∀ I : Finset D,
      P.map (fun ω => finiteDensePathEval D I (F ω)) =
      Q.map (fun ω => finiteDensePathEval D I (G ω))) :
    P.map F = Q.map G := by
  letI : IsProbabilityMeasure (P.map F) := Measure.isProbabilityMeasure_map hF
  letI : IsProbabilityMeasure (Q.map G) := Measure.isProbabilityMeasure_map hG
  apply continuous_path_laws_eq_of_finite_dense_restrictions D hDc hDd
  intro I
  have hE := finite_dense_path_eval_measurable (X := X) D I
  simp only [AEMeasurable.map_map_of_aemeasurable hE.aemeasurable hF,
    AEMeasurable.map_map_of_aemeasurable hE.aemeasurable hG]
  exact hfin I

end
end CriticalRange
