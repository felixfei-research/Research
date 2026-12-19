import MakPhysicalIncidence
import MakDegreeMoment
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Finset
open scoped ENNReal
namespace MakWindow
open WiredTransfer (Network)
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

noncomputable def degreeAt (N : Ω → Network V E) (P : ∀ ω, BoundedIncidence (N ω))
    (ω : Ω) (v : V) : ℕ :=
  ((P ω).inc v).card

/-- Cost-window degree deletion loss in half-incident convention.
Loops may only enlarge the bound; the physical finite/PWIT regimes are loopless. -/
theorem degree_deleted_incident_bound
    (N : Network V E) (P : BoundedIncidence N) (M : ℕ) (x : V)
    (hC : ∀ e, N.conductance e ≤ 1) :
    (∑ e ∈ P.inc x, if M < (P.inc x).card ∨ M < (P.inc (other N x e)).card
       then ENNReal.ofReal (N.conductance e) else 0) ≤
      (if M < (P.inc x).card then ((P.inc x).card : ℝ≥0∞) else 0) +
        ∑ e ∈ P.inc x, if M < (P.inc (other N x e)).card then (1:ℝ≥0∞) else 0 := by
  have hterm (e) :
      (if M < (P.inc x).card ∨ M < (P.inc (other N x e)).card
        then ENNReal.ofReal (N.conductance e) else 0) ≤
      (if M < (P.inc x).card then (1:ℝ≥0∞) else 0) +
        (if M < (P.inc (other N x e)).card then (1:ℝ≥0∞) else 0) := by
    have hs : ENNReal.ofReal (N.conductance e) ≤ 1 :=
      (ENNReal.ofReal_le_ofReal (hC e)).trans_eq ENNReal.ofReal_one
    by_cases h : M < (P.inc x).card <;> by_cases hk : M < (P.inc (other N x e)).card <;>
      simp [h,hk,hs]
    exact hs.trans le_add_self
  refine (sum_le_sum fun e _ => hterm e).trans_eq ?_
  rw [sum_add_distrib]
  by_cases h : M < (P.inc x).card <;> simp [h]

/-- Exact finite expected-high-degree cutoff estimate once a true degree
second moment bound has been checked for the underlying law. -/
theorem expected_high_degree_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Ω → ℕ) (hd : Measurable d) {D : ℝ} (hD : 0<D)
    (A : ℝ) (h₂ : Integrable (fun ω => (d ω : ℝ)^2) μ)
    (hA : (∫ ω, (d ω : ℝ)^2 ∂μ) ≤ A) :
    (∫ ω, if D < (d ω : ℝ) then (d ω : ℝ) else 0 ∂μ) ≤ A/D := by
  let f : Ω → ℝ := fun ω => if D < (d ω : ℝ) then (d ω : ℝ) else 0
  let g : Ω → ℝ := fun ω => (d ω : ℝ)^2 / D
  have hfmeas : Measurable f := by
    have hR : Measurable (fun ω => (d ω : ℝ)) := (measurable_of_countable (fun a : ℕ => (a : ℝ))).comp hd
    exact Measurable.ite (measurableSet_lt measurable_const hR) hR measurable_const
  have hg : Integrable g μ := h₂.div_const _
  have hf0 (ω) : 0 ≤ f ω := by unfold f; split_ifs <;> positivity
  have hb (ω) : f ω ≤ g ω := degree_weight_tail _ _ (by positivity) hD
  have hf : Integrable f μ :=
    hg.mono' hfmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf0 ω)]; exact hb ω)
  refine (integral_mono hf hg hb).trans ?_
  dsimp [g]
  rw [integral_div]
  exact div_le_div_of_nonneg_right hA hD.le
end MakWindow
