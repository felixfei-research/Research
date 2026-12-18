import FA1FFrontPositivePrefixes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Filter MeasureTheory
open scoped Topology BigOperators ENNReal
noncomputable section
namespace FA1FFront

def prefixReference {m : ℕ} (q : ℝ) (v : FiniteState m) : ℝ :=
  ∏ i : Fin m, proposalWeight q (v i)

lemma prefixReference_pos {m : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1) (v : FiniteState m) :
    0<prefixReference q v := by
  apply Finset.prod_pos
  intro i _
  unfold proposalWeight
  split
  · exact hq
  · exact sub_pos.mpr hQ

def prefixLaw {m : ℕ} (ρ : Measure State) (v : FiniteState m) : ℝ := ρ.real (prefixAtom v)

lemma prefixLaw_pos (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1) (ρ : Measure State)
    [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) (v : FiniteState m) :
    0<prefixLaw ρ v :=
  ENNReal.toReal_pos (actual_stationary_prefix_full_support m hq hQ ρ hρ v).ne' (measure_ne_top _ _)

def prefixLogLikelihood (m : ℕ) (q : ℝ) (ρ : Measure State) (x : State) : ℝ :=
  Real.log (prefixLaw ρ (restrictState m x) / prefixReference q (restrictState m x))

lemma prefixLogLikelihood_prefix (m : ℕ) (q : ℝ) (ρ : Measure State) :
    prefixObservable m (prefixLogLikelihood m q ρ) := by
  intro x y H
  have E : restrictState m x=restrictState m y := funext fun i=>H _ i.isLt
  simp only [prefixLogLikelihood,E]

lemma prefix_integral_exact {m : ℕ} (φ : FiniteState m→ℝ) (ρ : Measure State) [IsFiniteMeasure ρ] :
    (∫ x,φ (restrictState m x) ∂ρ)=∑ v : FiniteState m,prefixLaw ρ v*φ v := by
  have hm : Measurable (restrictState m) :=
    measurable_pi_lambda _ fun i=>measurable_pi_apply i.val
  rw [← integral_map hm.aemeasurable (measurable_of_finite φ).aestronglyMeasurable]
  have H : Integrable φ (ρ.map (restrictState m)) :=
    (BoundedContinuousFunction.mkOfCompact ⟨φ,continuous_of_discreteTopology⟩).integrable _
  rw [integral_fintype φ H]
  apply Finset.sum_congr rfl
  intro v _
  rw [Measure.real_def,Measure.map_apply hm (measurableSet_singleton v),smul_eq_mul]
  rfl

/-- Exact finite-prefix stationarity for the logarithm of the actual relative density.
The expectation is a finite sum over the genuine (m+1)-prefix marginal, which
includes the far neighbour and the observed pop bit, without resetting either. -/
theorem actual_prefix_entropy_stationary (m : ℕ) {q : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    ∑ v : FiniteState (m+1),
      prefixLaw ρ v*frontGenerator m q (prefixLogLikelihood m q ρ) (extendState (m+1) v)=0 := by
  let g := prefixLogLikelihood m q ρ
  let f := BoundedContinuousFunction.mkOfCompact ⟨g,continuous_of_prefixObservable
    (prefixLogLikelihood_prefix m q ρ)⟩
  have H := actual_stationary_front_cylinder_identity m hq hQ ρ hρ f
    (prefixLogLikelihood_prefix m q ρ)
  have HG : prefixObservable (m+1) (frontGenerator m q g) :=
    frontGenerator_prefix m q g (prefixLogLikelihood_prefix m q ρ)
  have E (x : State) :
      frontGenerator m q g x = frontGenerator m q g (extendState (m+1) (restrictState (m+1) x)) :=
    (HG _ _ (fun i hi=>extend_restrict_eq x hi)).symm
  rw [← prefix_integral_exact (fun v : FiniteState (m+1)=>frontGenerator m q g (extendState (m+1) v)) ρ]
  simpa only [← E] using H

#print axioms actual_prefix_entropy_stationary
end FA1FFront
