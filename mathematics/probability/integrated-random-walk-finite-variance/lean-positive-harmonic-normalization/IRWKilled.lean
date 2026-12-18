import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators
namespace IRWHarmonic
noncomputable section
abbrev State := ℝ×ℝ

def flight (z : State) (x : ℝ) : State := (z.1+z.2+x,z.2+x)

theorem measurable_flight : Measurable (fun q : State×ℝ=>flight q.1 q.2) := by
  unfold flight
  fun_prop

theorem measurable_flight_at (z : State) : Measurable (flight z) :=
  measurable_flight.comp (measurable_const.prodMk measurable_id)

def live : Set State := {z | 0<z.1}

theorem live_measurable : MeasurableSet live := measurableSet_lt measurable_const measurable_fst

noncomputable def unrestricted (μ : Measure ℝ) [IsFiniteMeasure μ] : Kernel State State where
  toFun z := μ.map (flight z)
  measurable' := by
    rw [Measure.measurable_measure]
    intro s hs
    simp_rw [Measure.map_apply (measurable_flight_at _) hs]
    exact measurable_measure_prodMk_left_finite (measurable_flight hs)

def admissible : Set State := live ∪ {(0,0)}

local instance : DecidablePred (fun x=>x ∈ admissible) := Classical.decPred _
theorem admissible_measurable : MeasurableSet admissible :=
  live_measurable.union (measurableSet_singleton _)

noncomputable def killed (μ : Measure ℝ) [IsFiniteMeasure μ] : Kernel State State :=
  Kernel.piecewise admissible_measurable ((unrestricted μ).restrict live_measurable) 0

instance killedFinite (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteKernel (killed μ) := by
  refine ⟨⟨μ Set.univ,measure_lt_top _ _,fun z=>?_⟩⟩
  unfold killed
  rw [Kernel.piecewise_apply]
  split_ifs
  · rw [Kernel.restrict_apply]
    change ((μ.map (flight z)).restrict live) Set.univ≤_
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.map_apply (measurable_flight_at z) live_measurable]
    exact measure_mono (Set.subset_univ _)
  · simp

noncomputable def killedStep (μ : Measure ℝ) [IsFiniteMeasure μ] : ℕ→Kernel State State
  | 0 => Kernel.id
  | n+1 => killedStep μ n ∘ₖ killed μ

instance killedStepFinite (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) : IsFiniteKernel (killedStep μ n) := by
  induction n with
  | zero => change IsFiniteKernel Kernel.id; infer_instance
  | succ n ih => change IsFiniteKernel (killedStep μ n ∘ₖ killed μ); infer_instance

theorem killed_step_other_side (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    killedStep μ (n+1)=killed μ ∘ₖ killedStep μ n := by
  induction n with
  | zero => simp [killedStep]
  | succ n ih =>
    change killedStep μ (n+1) ∘ₖ killed μ = killed μ ∘ₖ (killedStep μ n ∘ₖ killed μ)
    rw [ih,Kernel.comp_assoc]

noncomputable def expect (μ : Measure ℝ) [IsFiniteMeasure μ] (H : State→ℝ) (n : ℕ) (z : State) : ℝ :=
  ∫ v,H v ∂killedStep μ n z

noncomputable def defect (μ : Measure ℝ) [IsFiniteMeasure μ] (H : State→ℝ) (z : State) : ℝ :=
  (∫ v,H v ∂killed μ z)-H z

theorem expect_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (H : State→ℝ) (z : State) :
    expect μ H 0 z=H z := by simp [expect,killedStep,Kernel.id,Kernel.deterministic_apply]

theorem expect_measurable (μ : Measure ℝ) [IsFiniteMeasure μ] {H : State→ℝ}
    (hH : Measurable H) (n : ℕ) : Measurable (expect μ H n) :=
  hH.stronglyMeasurable.integral_kernel.measurable

theorem expect_first_step (μ : Measure ℝ) [IsFiniteMeasure μ]
    (H : State→ℝ) (n : ℕ) (z : State) (hi : Integrable H (killedStep μ (n+1) z)) :
    expect μ H (n+1) z=∫ v,expect μ H n v ∂killed μ z := by
  exact Kernel.integral_comp hi

theorem expect_defect (μ : Measure ℝ) [IsFiniteMeasure μ]
    (H : State→ℝ) (n : ℕ) (z : State)
    (hi : ∀ j,Integrable H (killedStep μ j z)) :
    expect μ H (n+1) z-expect μ H n z=expect μ (defect μ H) n z := by
  have hh := hi (n+1)
  rw [killed_step_other_side] at hh
  have H₁ := hh.integral_comp
  unfold expect
  rw [killed_step_other_side,Kernel.integral_comp hh,←integral_sub H₁ (hi n)]
  rfl

theorem killed_apply_exact (μ : Measure ℝ) [IsFiniteMeasure μ] (z : State)
    (hz : z∈admissible) {s : Set State} (hs : MeasurableSet s) :
    killed μ z s = μ {x | flight z x∈s ∧ 0<(flight z x).1} := by
  rw [killed,Kernel.piecewise_apply,if_pos hz,Kernel.restrict_apply,Measure.restrict_apply hs]
  exact Measure.map_apply (measurable_flight_at z) (hs.inter live_measurable)

end
end IRWHarmonic
