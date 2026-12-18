import TFIMWeightedWittenSolve
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace SignedTFIM
open MeasureTheory
open scoped InnerProductSpace
variable {X H : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma multiplier_memLp (A : X → H →L[ℝ] H) (hcA : Continuous A)
    (C : ℝ) (hC : ∀ x, ‖A x‖ ≤ C) (f : Lp H 2 μ) :
    MemLp (fun x => A x (f x)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => A x (f x)) μ :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hcA.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f))
  refine (Lp.memLp f).of_le_mul (c := C) hm (Filter.Eventually.of_forall fun x => ?_)
  exact ((A x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

noncomputable def pointwiseMultiplierₗ (A : X → H →L[ℝ] H) (hcA : Continuous A)
    (C : ℝ) (hC : ∀ x, ‖A x‖ ≤ C) : Lp H 2 μ →ₗ[ℝ] Lp H 2 μ where
  toFun f := (multiplier_memLp A hcA C hC f).toLp (fun x => A x (f x))
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(multiplier_memLp A hcA C hC (f+g)).coeFn_toLp,
      (multiplier_memLp A hcA C hC f).coeFn_toLp,
      (multiplier_memLp A hcA C hC g).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((multiplier_memLp A hcA C hC f).toLp _) ((multiplier_memLp A hcA C hC g).toLp _)]
      with x hfg hf hg hsum hSum
    trans A x ((f+g) x)
    · exact hfg
    · rw [hSum]
      change _ = ((multiplier_memLp A hcA C hC f).toLp _) x +
        ((multiplier_memLp A hcA C hC g).toLp _) x
      rw [hf,hg,hsum]
      exact (A x).map_add _ _
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(multiplier_memLp A hcA C hC (c • f)).coeFn_toLp,
      (multiplier_memLp A hcA C hC f).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((multiplier_memLp A hcA C hC f).toLp _)]
      with x hcf hf hs hS
    trans A x ((c • f) x)
    · exact hcf
    · change _ = ((c • (multiplier_memLp A hcA C hC f).toLp _) : Lp H 2 μ) x
      rw [hS]
      change _ = c • ((multiplier_memLp A hcA C hC f).toLp _) x
      rw [hf,hs]
      exact (A x).map_smul _ _

noncomputable def pointwiseMultiplier (A : X → H →L[ℝ] H) (hcA : Continuous A)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖A x‖ ≤ C) : Lp H 2 μ →L[ℝ] Lp H 2 μ :=
  (pointwiseMultiplierₗ A hcA C hC).mkContinuous C (fun f => by
    change ‖(multiplier_memLp A hcA C hC f).toLp _‖ ≤ C * ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    have hle : eLpNorm (fun x => A x (f x)) 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Filter.Eventually.of_forall fun x =>
        ((A x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))) _
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at H)

theorem pointwiseMultiplier_formLower (A : X → H →L[ℝ] H) (hcA : Continuous A)
    (C c : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖A x‖ ≤ C)
    (hA : ∀ x v, c*‖v‖^2 ≤ ⟪A x v,v⟫_ℝ) (f : Lp H 2 μ) :
    c*‖f‖^2 ≤ ⟪pointwiseMultiplier A hcA C hC0 hC f, f⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    ← integral_const_mul]
  apply integral_mono_ae ((MeasureTheory.L2.integrable_inner f f).const_mul c)
    (MeasureTheory.L2.integrable_inner _ _)
  filter_upwards [(multiplier_memLp A hcA C hC f).coeFn_toLp] with x hx
  change c * ⟪f x,f x⟫_ℝ ≤ ⟪((multiplier_memLp A hcA C hC f).toLp _) x, f x⟫_ℝ
  rw [hx, real_inner_self_eq_norm_sq]
  exact hA x (f x)

#print axioms pointwiseMultiplier_formLower
end SignedTFIM
