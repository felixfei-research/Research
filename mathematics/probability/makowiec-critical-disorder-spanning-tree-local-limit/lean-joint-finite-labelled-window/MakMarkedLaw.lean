import MakPattern
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Finset MeasureTheory Set Filter Matrix
open scoped Topology
namespace MakWindow
variable {E : Type*} [DecidableEq E]

noncomputable def minor (A : Finset E) (K : E → E → ℝ) : ℝ :=
  Matrix.det (fun x y : {i // i∈A} => K x.val y.val)

noncomputable def patternWeight (A B : Finset E) (K : E → E → ℝ) : ℝ :=
  ∑ S ∈ B.powerset, (-1:ℝ)^S.card * minor (A∪S) K

theorem minor_continuous (A : Finset E) : Continuous (minor A : (E → E → ℝ) → ℝ) := by
  unfold minor
  fun_prop

theorem patternWeight_continuous (A B : Finset E) : Continuous (patternWeight A B : (E → E → ℝ) → ℝ) := by
  unfold patternWeight
  exact continuous_finset_sum _ fun S _ => continuous_const.mul (minor_continuous _)

/-- The classical conditional weighted-tree/wired-forest transfer-current
identity, expressed only for inclusion tests. Kernel and observation may
be random as functions of the network. Borel multipliers distinguish
joint laws rather than annealed unlabelled marginal marking frequencies. -/
def HasConditionalTransfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (marks : Ω → E → Bool) (K : Ω → E → E → ℝ) (env : MeasurableSpace Ω) : Prop :=
  ∀ A : Finset E, ∀ f : Ω → ℝ, @Measurable Ω ℝ env inferInstance f →
    (∃ C : ℝ,∀ ω,|f ω|≤C) →
    (∫ ω, f ω * oneIf (includes marks A ω) ∂μ) = ∫ ω,f ω*minor A (K ω) ∂μ

theorem transfer_gives_exact_pattern {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Countable E] (marks : Ω → E → Bool) (K : Ω → E → E → ℝ)
    (hm : ∀ i,@Measurable Ω Bool mΩ inferInstance (fun ω => marks ω i))
    (env : MeasurableSpace Ω) (he : env≤mΩ) (hT : @HasConditionalTransfer E _ Ω mΩ μ marks K env)
    (hK : ∀ A : Finset E, Integrable (fun ω => minor A (K ω)) μ)
    (hKbound : ∀ A : Finset E, ∀ᵐ ω ∂μ, |minor A (K ω)| ≤ 1)
    (A B : Finset E) (f : Ω → ℝ) (hf : @Measurable Ω ℝ env inferInstance f)
    (hfb : ∃ C : ℝ,∀ ω,|f ω|≤C) :
    (∫ ω,f ω*oneIf (includes marks A ω ∧ absent marks B ω) ∂μ) =
      ∫ ω,f ω*patternWeight A B (K ω) ∂μ := by
  classical
  have hf0 : @Measurable Ω ℝ mΩ inferInstance f := hf.mono he le_rfl
  obtain ⟨C,hC⟩ := hfb
  have hL (S : Finset E) : Integrable (fun ω => f ω*oneIf (includes marks (A∪S) ω)) μ := by
    have heq : (fun ω => f ω*oneIf (includes marks (A∪S) ω)) =
        ({ω | includes marks (A∪S) ω} : Set Ω).indicator f := by
      funext ω
      by_cases h : includes marks (A∪S) ω <;> simp [oneIf,h,Set.indicator]
    rw [heq]
    have hi : Integrable f μ :=
      Integrable.mono' (integrable_const C) hf0.aestronglyMeasurable (Eventually.of_forall hC)
    exact hi.indicator (@measurable_includes E _ _ Ω mΩ marks hm _)
  have hR (S : Finset E) : Integrable (fun ω => f ω*minor (A∪S) (K ω)) μ := by
    apply Integrable.mono' (g := fun _ => C) (integrable_const _)
      (hf0.aestronglyMeasurable.mul (hK _).aestronglyMeasurable)
    filter_upwards [hKbound (A∪S)] with ω hω
    change |f ω * minor (A∪S) (K ω)| ≤ C
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans (by simpa using hC ω)
  have eL : (fun ω => f ω*oneIf (includes marks A ω ∧ absent marks B ω)) =
      fun ω => ∑ S∈B.powerset, (-1:ℝ)^S.card * (f ω*oneIf (includes marks (A∪S) ω)) := by
    funext ω
    rw [exact_pattern_inclusion_exclusion, mul_sum]
    apply sum_congr rfl
    intro S _
    ring
  have eR : (fun ω => f ω*patternWeight A B (K ω)) =
      fun ω => ∑ S∈B.powerset, (-1:ℝ)^S.card * (f ω*minor (A∪S) (K ω)) := by
    funext ω
    rw [patternWeight,mul_sum]
    apply sum_congr rfl
    intro S _
    ring
  rw [eL,eR,integral_finset_sum _ fun S _ => (hL S).const_mul _,
    integral_finset_sum _ fun S _ => (hR S).const_mul _]
  simp_rw [integral_const_mul,hT (A∪_) f hf ⟨C,hC⟩]

end MakWindow
