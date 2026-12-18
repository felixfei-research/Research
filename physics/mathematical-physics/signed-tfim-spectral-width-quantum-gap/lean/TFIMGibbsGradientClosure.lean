import TFIMGibbsTestGraph
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace SignedTFIM
open MeasureTheory
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem gibbs_integral_eq (μ : Measure E) (V g : E → ℝ) (hV : Continuous V) :
    (∫ x, g x ∂gibbsMeasure μ V) = ∫ x, g x * gibbsWeight V x ∂μ := by
  have hW : Continuous (gibbsWeight V) := Real.continuous_exp.comp hV.neg
  rw [gibbsMeasure, integral_withDensity_eq_integral_toReal_smul hW.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [gibbsWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

theorem gibbs_measure_directionalAdjoint
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) (e : E) (φ g : compactC1 (E := E)) :
    (∫ x, φ.val x * dirD e g.val x ∂gibbsMeasure μ V) =
      ∫ x, (φ.val x * dirD e V x - dirD e φ.val x) * g.val x ∂gibbsMeasure μ V := by
  rw [gibbs_integral_eq _ _ _ hV.continuous, gibbs_integral_eq _ _ _ hV.continuous]
  exact gibbsWeighted_IBP_compact μ V φ.val g.val hV φ.property.1 g.property.1 φ.property.2 e

noncomputable def formalAdjointTest (V : E → ℝ) (hV : ContDiff ℝ 1 V) (e : E)
    (φ : compactC1 (E := E)) : compactContinuous (E := E) := by
  refine ⟨fun x => φ.val x * dirD e V x - dirD e φ.val x, ?_, ?_⟩
  · exact (φ.property.1.continuous.mul
      (dirD_contDiff e V hV (show 0 + 1 ≤ (1 : WithTop ℕ∞) by norm_num)).continuous).sub
      (compactC1_dirD e φ).1
  · exact φ.property.2.mul_right.sub (compactC1_dirD e φ).2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma compactInnerLp (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (φ ψ : compactContinuous (E := E)) :
    ⟪compactContinuousLp (μ := ν) φ, compactContinuousLp (μ := ν) ψ⟫_ℝ =
      ∫ x, φ.val x * ψ.val x ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(compactContinuous_memLp (μ := ν) φ).coeFn_toLp,
      (compactContinuous_memLp (μ := ν) ψ).coeFn_toLp] with x hφ hψ
  change ⟪((compactContinuous_memLp (μ := ν) φ).toLp φ.val) x,
      ((compactContinuous_memLp (μ := ν) ψ).toLp ψ.val) x⟫_ℝ = _
  rw [hφ, hψ, real_inner_comm]
  rfl

theorem gibbs_L2_directionalAdjoint (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) (e : E) (φ g : compactC1 (E := E)) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ⟪testValueLp (μ := ν) φ, compactContinuousLp (μ := ν) (dirDTest e g)⟫_ℝ =
      ⟪compactContinuousLp (μ := ν) (formalAdjointTest V hV e φ), testValueLp (μ := ν) g⟫_ℝ := by
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  change ⟪compactContinuousLp (μ := gibbsMeasure μ V) (embedCompactTest φ),
      compactContinuousLp (μ := gibbsMeasure μ V) (dirDTest e g)⟫_ℝ =
        ⟪compactContinuousLp (μ := gibbsMeasure μ V) (formalAdjointTest V hV e φ),
          compactContinuousLp (μ := gibbsMeasure μ V) (embedCompactTest g)⟫_ℝ
  rw [compactInnerLp, compactInnerLp]
  exact gibbs_measure_directionalAdjoint μ V hV e φ g

/-- The same adjoint identity on all points of the closed directional energy graph. -/
theorem gibbs_closedGraph_directionalAdjoint (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) (e : E) (φ : compactC1 (E := E)) (s : ℝ) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ∀ a ∈ (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
        ((compactContinuousLp (μ := ν)).comp (dirDTest e)) s)).topologicalClosure,
      s * ⟪testValueLp (μ := ν) φ, a.snd⟫_ℝ =
        ⟪compactContinuousLp (μ := ν) (formalAdjointTest V hV e φ), a.fst⟫_ℝ := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  let T := scaledEnergyGraph (testValueLp (μ := ν)) ((compactContinuousLp (μ := ν)).comp (dirDTest e)) s
  dsimp only
  intro a ha
  have hclosed : IsClosed {b : WithLp 2 (Lp ℝ 2 ν × Lp ℝ 2 ν) |
      s * ⟪testValueLp (μ := ν) φ, b.snd⟫_ℝ =
        ⟪compactContinuousLp (μ := ν) (formalAdjointTest V hV e φ), b.fst⟫_ℝ} :=
    isClosed_eq (continuous_const.mul (continuous_const.inner (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _))))
      (continuous_const.inner (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)))
  have hle : (LinearMap.range T : Set (WithLp 2 (Lp ℝ 2 ν × Lp ℝ 2 ν))) ⊆ {b | s * ⟪testValueLp (μ := ν) φ, b.snd⟫_ℝ = ⟪compactContinuousLp (μ := ν) (formalAdjointTest V hV e φ), b.fst⟫_ℝ} := by
    rintro b ⟨x, rfl⟩
    change s * ⟪testValueLp (μ := ν) φ, compactContinuousLp (μ := ν) (dirDTest e x)⟫_ℝ =
      ⟪compactContinuousLp (μ := ν) (formalAdjointTest V hV e φ), s • testValueLp (μ := ν) x⟫_ℝ
    rw [real_inner_smul_right, gibbs_L2_directionalAdjoint μ V hV e φ x]
  exact closure_minimal hle hclosed ha

#print axioms gibbs_closedGraph_directionalAdjoint
#print axioms gibbs_L2_directionalAdjoint
#print axioms gibbs_measure_directionalAdjoint
end SignedTFIM
