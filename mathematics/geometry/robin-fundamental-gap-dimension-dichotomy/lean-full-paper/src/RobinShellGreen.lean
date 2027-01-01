import RobinSurfaceCutoffDerivative
import SteklovWeakGlue
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}

theorem shell_green_identity (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) {φ : Point dim→ℝ} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ) (v : Point dim) :
    (∫ x, shellCutoff K c ε x * lineDeriv ℝ φ x v) =
    ε⁻¹ * ∫ x in {x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1},
       fderiv ℝ (radialGauge K c) (x-c) v * φ x := by
  obtain ⟨L,hL⟩ := shell_cutoff_lipschitz K hc ε
  have H := SharpSteklov.weak_lineDeriv_open_of_lipschitzOn (volume : Measure (Point dim))
    isOpen_univ (hL.lipschitzOnWith (s:=univ)) hφ hφc (subset_univ _) v
  simp only [Measure.restrict_univ] at H
  have hD := shell_cutoff_derivative_ae K hc hε hε1 v
  have E : (∫ x, lineDeriv ℝ (shellCutoff K c ε) x v * φ x) =
      ∫ x, {x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1}.indicator
         (fun x => -(ε⁻¹ * fderiv ℝ (radialGauge K c) (x-c) v)*φ x) x := by
    apply integral_congr_ae
    filter_upwards [hD] with x hx
    rw [hx]
    by_cases h : x∈{x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1}
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h,zero_mul]
  rw [E,integral_indicator] at H
  · simp_rw [neg_mul,mul_assoc] at H
    rw [integral_neg,integral_const_mul] at H
    linarith
  · exact ((centered_gauge_continuous K hc).measurable measurableSet_Ioo)
#print axioms shell_green_identity
end RobinFull
