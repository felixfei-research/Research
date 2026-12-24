/-
The common-form-domain weak limit at the actual essential edge. The
compactness input is weak graph subsequential compactness, not norm
compactness of the physical states. No threshold eigenvector is created
by completing the limiting form equation.
-/
import FroehlichMassEdgeActualShiftedFibreTangent
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Complex.Basic

open Set Filter
open scoped Topology InnerProductSpace

noncomputable section
namespace FroehlichMassEdgeTangency

section Graph
variable {Q H : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def WeakGraphLimit (x : ℕ → Q) (u : Q) : Prop :=
  ∀ T : Q →L[ℂ] ℂ, Tendsto (fun j => T (x j)) atTop (𝓝 (T u))

private theorem strict_mono_index_goes_to_infinity {i : ℕ → ℕ} (hi : StrictMono i) :
    Tendsto i atTop atTop := by
  have h (n : ℕ) : n ≤ i n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n hn => exact Nat.succ_le_of_lt (hn.trans_lt (hi (Nat.lt_succ_self n)))
  exact tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun j hj => hj.trans (h j)

theorem actual_closed_form_equation_survives_weak_limit
    (J : Q →L[ℂ] H) (a : Q → Q →L[ℂ] ℂ) (aN : ℕ → Q → Q → ℂ)
    (x : ℕ → Q) (u : Q) (e η : ℕ → ℝ) (Estar M : ℝ)
    (hWeak : WeakGraphLimit x u)
    (hE : Tendsto e atTop (𝓝 Estar)) (hη : Tendsto η atTop (𝓝 0))
    (hηNonneg : ∀ j, 0 ≤ η j) (hNorm : ∀ j, ‖x j‖ ≤ M)
    (hForm : ∀ j v w, ‖aN j v w-a v w‖ ≤ η j*‖v‖*‖w‖)
    (hEig : ∀ j v, aN j v (x j) = (e j : ℂ)*⟪J v,J (x j)⟫_ℂ) :
    ∀ v, a v u = (Estar : ℂ)*⟪J v,J u⟫_ℂ := by
  intro v
  let innerTest : Q →L[ℂ] ℂ := (innerSL ℂ (J v)).comp J
  have hF := hWeak (a v)
  have hIn : Tendsto (fun j => ⟪J v,J (x j)⟫_ℂ) atTop (𝓝 ⟪J v,J u⟫_ℂ) := by
    simpa only [innerTest,ContinuousLinearMap.comp_apply,innerSL_apply] using hWeak innerTest
  have hV : Tendsto (fun _ : ℕ => ‖v‖) atTop (𝓝 ‖v‖) := tendsto_const_nhds
  have hM : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
  have hBound : Tendsto (fun j => η j*‖v‖*M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hη.mul hV).mul hM
  have hDiff : Tendsto (fun j => aN j v (x j)-a v (x j)) atTop (𝓝 (0:ℂ)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    refine ((tendsto_order.1 hBound).2 ε hε).mono fun j hj => ?_
    rw [dist_zero_right]
    exact ((hForm j v (x j)).trans
      (mul_le_mul_of_nonneg_left (hNorm j) (mul_nonneg (hηNonneg j) (norm_nonneg v)))).trans_lt hj
  have heq : (fun j => a v (x j)+(aN j v (x j)-a v (x j))) =ᶠ[atTop]
      (fun j => (e j : ℂ)*⟪J v,J (x j)⟫_ℂ) :=
    Eventually.of_forall fun j => by
      calc
        _ = aN j v (x j) := by ring
        _ = _ := hEig j v
  simpa only [add_zero] using tendsto_nhds_unique_of_eventuallyEq
    (hF.add hDiff) (hE.ofReal.mul hIn) heq

/-- Weak nullity in the physical Fock space follows from the absence of
a nonzero form eigenvector at the edge. Compactness is required only
for subsequences in the common graph domain. -/
theorem actual_edge_states_weakly_null
    (J : Q →L[ℂ] H) (a : Q → Q →L[ℂ] ℂ) (aN : ℕ → Q → Q → ℂ)
    (x : ℕ → Q) (e η : ℕ → ℝ) (Estar M : ℝ)
    (hE : Tendsto e atTop (𝓝 Estar)) (hη : Tendsto η atTop (𝓝 0))
    (hηNonneg : ∀ j, 0 ≤ η j) (hNorm : ∀ j, ‖x j‖ ≤ M)
    (hForm : ∀ j v w, ‖aN j v w-a v w‖ ≤ η j*‖v‖*‖w‖)
    (hEig : ∀ j v, aN j v (x j) = (e j : ℂ)*⟪J v,J (x j)⟫_ℂ)
    (hCompact : ∀ i : ℕ → ℕ, StrictMono i →
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∃ u : Q, WeakGraphLimit (fun j => x (i (k j))) u)
    (hNoEdge : ∀ u, (∀ v, a v u = (Estar : ℂ)*⟪J v,J u⟫_ℂ) → J u = 0) :
    ∀ z : H, Tendsto (fun j => ⟪z,J (x j)⟫_ℂ) atTop (𝓝 0) := by
  intro z
  by_contra h
  have hn : ¬ ∀ ε > 0, ∀ᶠ j in atTop, dist ⟪z,J (x j)⟫_ℂ 0 < ε :=
    fun h' => h (Metric.tendsto_nhds.2 h')
  push_neg at hn
  obtain ⟨ε,hε,hBad⟩ := hn
  have hFreq : ∃ᶠ j in atTop, ε ≤ ‖⟪z,J (x j)⟫_ℂ‖ := by
    change ¬ ∀ᶠ j in atTop, ¬ ε ≤ ‖⟪z,J (x j)⟫_ℂ‖
    simpa only [not_le,dist_zero_right] using hBad
  obtain ⟨i,hi,hiBad⟩ := extraction_of_frequently_atTop hFreq
  obtain ⟨k,hk,u,hu⟩ := hCompact i hi
  let p := i ∘ k
  have hp : Tendsto p atTop atTop :=
    (strict_mono_index_goes_to_infinity hi).comp (strict_mono_index_goes_to_infinity hk)
  have hLim := actual_closed_form_equation_survives_weak_limit J a (fun j => aN (p j))
    (fun j => x (p j)) u (fun j => e (p j)) (fun j => η (p j)) Estar M
    hu (hE.comp hp) (hη.comp hp) (fun j => hηNonneg (p j)) (fun j => hNorm (p j))
    (fun j => hForm (p j)) (fun j => hEig (p j))
  have hz : J u = 0 := hNoEdge u hLim
  let S : Q →L[ℂ] ℂ := (innerSL ℂ z).comp J
  have hT : Tendsto (fun j => ⟪z,J (x (p j))⟫_ℂ) atTop (𝓝 0) := by
    simpa only [p,S,ContinuousLinearMap.comp_apply,innerSL_apply,hz,inner_zero_right] using hu S
  have he := (Metric.tendsto_nhds.1 hT) ε hε
  obtain ⟨j,hj⟩ := he.exists
  rw [dist_zero_right] at hj
  exact (not_lt_of_ge (hiBad (k j))) hj

end Graph
end FroehlichMassEdgeTangency

#print axioms FroehlichMassEdgeTangency.actual_closed_form_equation_survives_weak_limit
#print axioms FroehlichMassEdgeTangency.actual_edge_states_weakly_null
