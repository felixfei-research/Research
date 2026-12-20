import FermionicRecovery.ExactDisjointPureMerge

/-!
# The exact recombined state has the actual added weak gradient
This uses weak distributional linearity and literal complex probabilities.
The squared L² and derivative distance from the retained state is exactly
the mass and kinetic of the residual, independently of any inference about
derivatives on support boundaries.
-/
open MeasureTheory Filter Set Function
open scoped ContDiff
namespace FermionicRecovery
open FermionicCompactness
set_option maxHeartbeats 900000

section RealAddition
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

private theorem actualCompactTestMemLp {f : X → ℝ}
    (hC : Continuous f) (hK : HasCompactSupport f) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hC.aestronglyMeasurable).mpr
    ((hC.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hK.mul_right))

theorem exactWeakStateAdd (w : X) (u v q r : X → ℝ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hq : MemLp q 2 μ) (hr : MemLp r 2 μ)
    (hU : FermionicReservoir.IsWeakDirectionalDerivative (μ := μ) w u q)
    (hV : FermionicReservoir.IsWeakDirectionalDerivative (μ := μ) w v r) :
    FermionicReservoir.IsWeakDirectionalDerivative (μ := μ) w (u+v) (q+r) := by
  intro φ hφ hK
  let F (x : X) := fderiv ℝ φ x w
  have hF : MemLp F 2 μ := actualCompactTestMemLp
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hK.fderiv_apply ℝ w)
  have hT : MemLp φ 2 μ := actualCompactTestMemLp hφ.continuous hK
  have huP : Integrable (fun x => fderiv ℝ φ x w * u x) μ := hF.integrable_mul hu
  have hvP : Integrable (fun x => fderiv ℝ φ x w * v x) μ := hF.integrable_mul hv
  have hqP : Integrable (fun x => φ x * q x) μ := hT.integrable_mul hq
  have hrP : Integrable (fun x => φ x * r x) μ := hT.integrable_mul hr
  simp only [Pi.add_apply,mul_add]
  rw [integral_add huP hvP,integral_add hqP hrP,hU φ hφ hK,hV φ hφ hK] <;> ring

end RealAddition

variable {d n : ℕ}

private theorem actual_complex_components_memLp
    (u : PhysicalConfig d n → ℂ) (hu : Measurable u)
    (hSq : Integrable (complexConfigurationProbability u) volume) :
    MemLp (fun X => (u X).re) 2 volume ∧ MemLp (fun X => (u X).im) 2 volume := by
  have hR := Complex.continuous_re.measurable.comp hu
  have hI := Complex.continuous_im.measurable.comp hu
  constructor
  · apply (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mpr
    refine hSq.mono' (hR.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (component_squares_le_complexProbability (u X)).1
  · apply (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mpr
    refine hSq.mono' (hI.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (component_squares_le_complexProbability (u X)).2

theorem exactComplexPhysicalWeakStateAdd
    (u v : PhysicalConfig d n → ℂ) (q r : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hu : Measurable u) (hv : Measurable v)
    (hU : Integrable (complexConfigurationProbability u) volume)
    (hV : Integrable (complexConfigurationProbability v) volume)
    (hQ : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p u (q p))
    (hR : ∀ p, Measurable (r p) ∧ Integrable (complexConfigurationProbability (r p)) volume ∧
      complexPhysicalWeakDerivative p v (r p)) :
    ∀ p, Measurable (q p+r p) ∧ Integrable (complexConfigurationProbability (q p+r p)) volume ∧
      complexPhysicalWeakDerivative p (u+v) (q p+r p) := by
  intro p
  have hP := (actual_complex_power_memLp (q p) (hQ p).1 (hQ p).2.1).add
    (actual_complex_power_memLp (r p) (hR p).1 (hR p).2.1)
  have hK : Integrable (complexConfigurationProbability (q p+r p)) volume := by
    change Integrable (fun X => Complex.normSq ((q p+r p) X)) volume
    simpa only [Complex.normSq_eq_norm_sq] using (memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).mp hP
  have hUC := actual_complex_components_memLp u hu hU
  have hVC := actual_complex_components_memLp v hv hV
  have hQC := actual_complex_components_memLp (q p) (hQ p).1 (hQ p).2.1
  have hRC := actual_complex_components_memLp (r p) (hR p).1 (hR p).2.1
  refine ⟨(hQ p).1.add (hR p).1,hK,?_,?_⟩
  · simpa only [complexPhysicalWeakDerivative,Pi.add_apply,Complex.add_re] using
      exactWeakStateAdd _ _ _ _ _ hUC.1 hVC.1 hQC.1 hRC.1 (hQ p).2.2.1 (hR p).2.2.1
  · simpa only [complexPhysicalWeakDerivative,Pi.add_apply,Complex.add_im] using
      exactWeakStateAdd _ _ _ _ _ hUC.2 hVC.2 hQC.2 hRC.2 (hQ p).2.2.2 (hR p).2.2.2

theorem exact_repair_distance_eq_residual_cost
    (u v : PhysicalConfig d n → ℂ) (q r : PhysicalAxis d n → PhysicalConfig d n → ℂ) :
    (∫ X, Complex.normSq ((u+v) X-u X)) = ∫ X, complexConfigurationProbability v X ∧
    (∑ p, ∫ X, Complex.normSq ((q p+r p) X-q p X)) = actualComplexKinetic r := by
  constructor
  · change (∫ X, Complex.normSq (u X+v X-u X)) = ∫ X, Complex.normSq (v X)
    simp only [add_sub_cancel_left]
  · change (∑ p, ∫ X, Complex.normSq (q p X+r p X-q p X)) =
      ∑ p, ∫ X, Complex.normSq (r p X)
    simp only [add_sub_cancel_left]

end FermionicRecovery
