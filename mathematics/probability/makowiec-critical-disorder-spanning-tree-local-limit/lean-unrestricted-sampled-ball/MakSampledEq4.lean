import MakSampledCostBound
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω V E : Type*} [mΩ : MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Countable E]

noncomputable def sampledLongCount (N : Ω→Network V E) (p : Ω→E→Prop)
    (m : Ω→E→Bool) (o : Ω→V) (ω : Ω) : ℝ≥0∞ :=
  ∑' e, if (p ω e ∧ ((N ω).head e=o ω ∨ (N ω).tail e=o ω)) ∧ m ω e=true then 1 else 0

/-- Actual marked count in the original cost tail, obtained by the
conditional singleton minors, not by a hypothesis on sampled degrees. -/
theorem sampled_long_edge_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (N : Ω→Network V E) (p : Ω→E→Prop) (m : Ω→E→Bool) (o : Ω→V)
    (env : {m : MeasurableSpace Ω // m≤mΩ})
    (hP : ∀ e,@MeasurableSet Ω env.val {ω | p ω e ∧ ((N ω).head e=o ω ∨ (N ω).tail e=o ω)})
    (hm : ∀ e,Measurable (fun ω => m ω e))
    (hK : ∀ e,Measurable (fun ω => wiredKernel (N ω) e e))
    (hKn : ∀ ω e,0≤wiredKernel (N ω) e e) (hKb : ∀ ω e,wiredKernel (N ω) e e≤1)
    (hLaw : HasConditionalTransfer μ m (fun ω => wiredKernel (N ω)) env.val)
    {ε : ℝ} (hε : 0<ε)
    (hLoss : Measurable (fun ω => incidentProjectionLoss (N ω) ε (o ω)))
    (hCost : Measurable (fun ω => incidentCost (N ω) (p ω) (o ω)))
    :
    (∫⁻ ω,sampledLongCount N p m o ω ∂μ) ≤
      (∫⁻ ω,incidentProjectionLoss (N ω) ε (o ω) ∂μ) +
         ENNReal.ofReal (2/ε) * ∫⁻ ω,incidentCost (N ω) (p ω) (o ω) ∂μ := by
  classical
  let Q (ω : Ω) (e : E) := p ω e ∧ ((N ω).head e=o ω ∨ (N ω).tail e=o ω)
  have hq (e : E) : MeasurableSet {ω | Q ω e} := env.property _ (hP e)
  have hI (e : E) : Measurable (fun ω => if Q ω e ∧ m ω e=true then 1 else (0:ℝ≥0∞)) :=
    Measurable.ite ((hq e).inter (hm e (measurableSet_singleton true))) measurable_const measurable_const
  have hl (e : E) : Measurable (fun ω => if Q ω e then ENNReal.ofReal (wiredKernel (N ω) e e) else 0) :=
    Measurable.ite (hq e) (ENNReal.measurable_ofReal.comp (hK e)) measurable_const
  have he : (∫⁻ ω,sampledLongCount N p m o ω ∂μ) =
      ∫⁻ ω,∑' e, if Q ω e then ENNReal.ofReal (wiredKernel (N ω) e e) else 0 ∂μ := by
    unfold sampledLongCount
    change (∫⁻ ω,∑' e,if Q ω e ∧ m ω e=true then 1 else (0:ℝ≥0∞) ∂μ) = _
    rw [lintegral_tsum (fun e => (hI e).aemeasurable),lintegral_tsum (fun e => (hl e).aemeasurable)]
    apply tsum_congr
    intro e
    convert long_marked_singleton_expectation μ m
      (fun ω => wiredKernel (N ω)) env Q hP hm hK hKn hKb hLaw e using 1
    all_goals
      apply lintegral_congr
      intro ω
      by_cases h : Q ω e <;> cases hm' : m ω e <;> simp [h,hm']
  rw [he]
  refine (lintegral_mono (g := fun ω => incidentProjectionLoss (N ω) ε (o ω) + ENNReal.ofReal (2/ε)*incidentCost (N ω) (p ω) (o ω)) fun ω => ?_).trans_eq ?_
  · calc
      (∑' e, if Q ω e then ENNReal.ofReal (wiredKernel (N ω) e e) else 0) ≤
          ∑' e, ((if (N ω).head e=o ω ∨ (N ω).tail e=o ω then
            ENNReal.ofReal (wiredKernel (N ω) e e-regularizedKernel (N ω) ε e e) else 0) +
            ENNReal.ofReal (2/ε)*(if Q ω e then ENNReal.ofReal ((N ω).conductance e) else 0)) := by
        apply ENNReal.tsum_le_tsum
        intro e
        by_cases h : Q ω e
        · simpa only [if_pos h,if_pos h.2] using diagonal_long_edge_split (N ω) hε e
        · simp [h]
      _ = incidentProjectionLoss (N ω) ε (o ω) + ENNReal.ofReal (2/ε)*incidentCost (N ω) (p ω) (o ω) := by
        rw [ENNReal.tsum_add,ENNReal.tsum_mul_left]
        rfl
  · rw [lintegral_add_left hLoss,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
end MakWindow
