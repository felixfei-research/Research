import WassersteinAllP
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

def scalarDrop (q : ℝ×ℝ) : ℝ≥0∞ := ENNReal.ofReal ((q.1-q.2)^4)

def twoCoordinateDrop (q : Plane×Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((physicalDistance q.1 q.2)^4)

def axisPair (q : Plane×Plane) (i : Fin 2) : ℝ×ℝ :=
  if i=0 then (q.1.1,q.2.1) else (q.1.2,q.2.2)

theorem measurable_axisPair (i : Fin 2) : Measurable (fun q => axisPair q i) := by
  unfold axisPair
  split_ifs <;> fun_prop

theorem four_cost_ge_axes (q : Plane×Plane) :
    scalarDrop (axisPair q 0)+scalarDrop (axisPair q 1) ≤ twoCoordinateDrop q := by
  unfold scalarDrop twoCoordinateDrop physicalDistance axisPair
  simp only [if_true,if_neg (show (1:Fin 2)≠0 by decide)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : (Real.sqrt ((q.1.1-q.2.1)^2+(q.1.2-q.2.2)^2))^4 =
      ((q.1.1-q.2.1)^2+(q.1.2-q.2.2)^2)^2 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul,Real.sq_sqrt (by positivity)]
  rw [h]
  nlinarith [mul_nonneg (sq_nonneg (q.1.1-q.2.1)) (sq_nonneg (q.1.2-q.2.2))]

theorem axisPair_marginals (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : Coupling (μ.prod μ) (ν.prod ν)) (i : Fin 2) :
    ((π.val.map (fun q => axisPair q i)).map Prod.fst = μ) ∧
      ((π.val.map (fun q => axisPair q i)).map Prod.snd = ν) := by
  have hi := measurable_axisPair i
  rw [Measure.map_map measurable_fst hi,Measure.map_map measurable_snd hi]
  fin_cases i
  · change π.val.map (Prod.fst ∘ Prod.fst) = μ ∧ π.val.map (Prod.fst ∘ Prod.snd) = ν
    rw [← Measure.map_map measurable_fst measurable_fst,
      ← Measure.map_map measurable_fst measurable_snd,π.property.1,π.property.2]
    simp
  · change π.val.map (Prod.snd ∘ Prod.fst) = μ ∧ π.val.map (Prod.snd ∘ Prod.snd) = ν
    rw [← Measure.map_map measurable_snd measurable_fst,
      ← Measure.map_map measurable_snd measurable_snd,π.property.1,π.property.2]
    simp

theorem four_cost_sum_marginals (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (π : Coupling (μ.prod μ) (ν.prod ν))
    (c : ℝ≥0∞)
    (hmin : ∀ κ : Measure (ℝ×ℝ), κ.map Prod.fst = μ → κ.map Prod.snd = ν →
      c ≤ ∫⁻ q, scalarDrop q ∂κ) :
    2*c ≤ ∫⁻ q, twoCoordinateDrop q ∂π.val := by
  have hm : Measurable scalarDrop := by unfold scalarDrop; fun_prop
  have h (i : Fin 2) : c ≤ ∫⁻ q, scalarDrop (axisPair q i) ∂π.val := by
    obtain ⟨h₁,h₂⟩ := axisPair_marginals μ ν π i
    simpa only [lintegral_map hm (measurable_axisPair i)] using hmin _ h₁ h₂
  rw [two_mul]
  refine (add_le_add (h 0) (h 1)).trans ?_
  have hM : Measurable (fun q : Plane×Plane => scalarDrop (axisPair q 0)) := hm.comp (measurable_axisPair 0)
  rw [← lintegral_add_left hM]
  exact lintegral_mono four_cost_ge_axes

end HermiteGap
