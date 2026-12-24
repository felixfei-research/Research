import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Actual random occupation pushforward and its joint law. Tonelli and
Borel--Cantelli statements below use the original product experiment
(ω,t) ↦ (ω,X(ω,t)). In particular, neither a joint kernel nor the
pathwise almost-everywhere transfer is assumed. The critical tail
estimate needed to make the displayed exceptional probabilities summable
is a separate part of the main fBM proof. -/

open Filter Set MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalRange

variable {Ω T X : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace X]

noncomputable def occupationOf (ν : Measure T) (x : Ω × T → X) (ω : Ω) : Measure X :=
  Measure.map (fun t => x (ω,t)) ν

def occupationJointEvaluation (x : Ω × T → X) (p : Ω × T) : Ω × X := (p.1,x p)

noncomputable def occupationJointLaw (P : Measure Ω) (ν : Measure T)
    (x : Ω × T → X) : Measure (Ω × X) :=
  Measure.map (occupationJointEvaluation x) (P.prod ν)

private theorem occupationEval_measurable {x : Ω × T → X} (hx : Measurable x) :
    Measurable (occupationJointEvaluation x) := measurable_fst.prodMk hx

private theorem occupationFiber_measurable {x : Ω × T → X} (hx : Measurable x) (ω : Ω) :
    Measurable (fun t => x (ω,t)) := hx.comp measurable_prodMk_left

theorem occupationJointLaw_normalized (P : Measure Ω) (ν : Measure T)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {x : Ω × T → X} (hx : Measurable x) : occupationJointLaw P ν x univ = 1 := by
  unfold occupationJointLaw
  rw [Measure.map_apply (occupationEval_measurable hx) MeasurableSet.univ,preimage_univ,measure_univ]

/-- Literal equality with the usual disintegrated occupation integral. -/
theorem lintegral_occupationJointLaw (P : Measure Ω) (ν : Measure T) [SFinite ν]
    {x : Ω × T → X} (hx : Measurable x) (F : Ω × X → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂occupationJointLaw P ν x) =
      ∫⁻ ω, ∫⁻ y, F (ω,y) ∂occupationOf ν x ω ∂P := by
  unfold occupationJointLaw
  calc
    _ = ∫⁻ p : Ω × T, F (occupationJointEvaluation x p) ∂(P.prod ν) :=
      lintegral_map hF (occupationEval_measurable hx)
    _ = ∫⁻ ω, ∫⁻ t, F (ω,x (ω,t)) ∂ν ∂P :=
      lintegral_prod (μ := P) (ν := ν) (fun p : Ω × T => F (occupationJointEvaluation x p))
        (hF.comp (occupationEval_measurable hx)).aemeasurable
    _ = _ := lintegral_congr (fun ω =>
      (lintegral_map (hF.comp measurable_prodMk_left) (occupationFiber_measurable hx ω)).symm)

/-- The a.e. statement for the true joint law is equivalent to the
pathwise a.e. statement under the actual pushforward occupation. -/
theorem ae_occupationJointLaw_iff (P : Measure Ω) (ν : Measure T) [SFinite ν]
    {x : Ω × T → X} (hx : Measurable x) (G : Ω × X → Prop)
    (hG : MeasurableSet {p | G p}) :
    (∀ᵐ p ∂occupationJointLaw P ν x, G p) ↔
      ∀ᵐ ω ∂P, ∀ᵐ y ∂occupationOf ν x ω, G (ω,y) := by
  have he := occupationEval_measurable hx
  rw [occupationJointLaw,ae_map_iff he.aemeasurable hG]
  have hpre : MeasurableSet {p : Ω × T | G (occupationJointEvaluation x p)} := he hG
  rw [Measure.ae_prod_iff_ae_ae (μ := P) (ν := ν) hpre]
  have ht (ω : Ω) : (∀ᵐ y ∂occupationOf ν x ω, G (ω,y)) ↔ ∀ᵐ t ∂ν, G (ω,x (ω,t)) := by
    unfold occupationOf
    exact ae_map_iff (occupationFiber_measurable hx ω).aemeasurable (measurable_prodMk_left hG)
  constructor
  · intro h
    filter_upwards [h] with ω hω
    exact (ht ω).mpr hω
  · intro h
    filter_upwards [h] with ω hω
    exact (ht ω).mp hω

/-- The exact stochastic-to-pathwise quantifier step, once the joint
exceptional probabilities have actually been proved summable. -/
theorem occupation_eventually_avoids_summable_bad (P : Measure Ω) (ν : Measure T) [SFinite ν]
    {x : Ω × T → X} (hx : Measurable x) (bad : ℕ → Set (Ω × X))
    (hb : ∀ n, MeasurableSet (bad n))
    (hsum : (∑' n, occupationJointLaw P ν x (bad n)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂occupationOf ν x ω, ∀ᶠ n in atTop, (ω,y) ∉ bad n := by
  have hs : MeasurableSet {p : Ω × X | ∀ᶠ n in atTop, p ∉ bad n} := by
    have he : {p : Ω × X | ∀ᶠ n in atTop, p ∉ bad n} = ⋃ m : ℕ, ⋂ n : ℕ, ⋂ _ : m ≤ n, (bad n)ᶜ := by
      ext p
      simp only [mem_setOf_eq,Filter.eventually_atTop,mem_iUnion,mem_iInter,mem_compl_iff]
    rw [he]
    exact MeasurableSet.iUnion (fun _ => MeasurableSet.iInter (fun n =>
      MeasurableSet.iInter (fun _ => (hb n).compl)))
  exact (ae_occupationJointLaw_iff P ν hx _ hs).mp (ae_eventually_notMem hsum)

variable [PseudoEMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Joint measurability of the actual random occupation ball mass at each
radius, sufficient for countably many cutoffs. -/
theorem measurable_occupation_ball (ν : Measure T) [SFinite ν]
    {x : Ω × T → X} (hx : Measurable x) (r : ℝ≥0∞) :
    Measurable (fun p : Ω × X => occupationOf ν x p.1 (EMetric.ball p.2 r)) := by
  let S : Set ((Ω × X) × T) := {p | edist (x (p.1.1,p.2)) p.1.2 < r}
  have hf : Measurable (fun p : (Ω × X) × T => x (p.1.1,p.2)) :=
    hx.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hg : Measurable (fun p : (Ω × X) × T => p.1.2) := measurable_snd.comp measurable_fst
  have hs : MeasurableSet S := measurableSet_lt (measurable_edist.comp (hf.prodMk hg)) measurable_const
  have hi : Measurable (S.indicator (1 : (Ω × X) × T → ℝ≥0∞)) := measurable_const.indicator hs
  have hmi := hi.lintegral_prod_right' (ν := ν)
  convert hmi using 1
  funext p
  let U : Set T := (fun t => x (p.1,t)) ⁻¹' EMetric.ball p.2 r
  have hU : MeasurableSet U := occupationFiber_measurable hx p.1 EMetric.isOpen_ball.measurableSet
  rw [occupationOf, Measure.map_apply (occupationFiber_measurable hx p.1) EMetric.isOpen_ball.measurableSet]
  change ν U = ∫⁻ t, U.indicator (1 : T → ℝ≥0∞) t ∂ν
  exact (lintegral_indicator_one hU).symm

end CriticalRange
