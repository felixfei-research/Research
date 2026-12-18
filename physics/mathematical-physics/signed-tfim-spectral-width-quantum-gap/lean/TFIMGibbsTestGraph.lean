import TFIMWeightedDiffusionCore
import TFIMWeakResolvent
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.Const

namespace SignedTFIM
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def compactC1 : Submodule ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ 1 f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun ⟨hc,hk⟩ ⟨hd,hl⟩ => ⟨hc.add hd, hk.add hl⟩
  smul_mem' c _ := fun ⟨hc,hk⟩ => ⟨hc.const_smul c, (HasCompactSupport.smul_left (f := fun _ : E => c) hk)⟩

def compactContinuous : Submodule ℝ (E → ℝ) where
  carrier := {f | Continuous f ∧ HasCompactSupport f}
  zero_mem' := ⟨continuous_const, HasCompactSupport.zero⟩
  add_mem' := fun ⟨hc,hk⟩ ⟨hd,hl⟩ => ⟨hc.add hd, hk.add hl⟩
  smul_mem' c _ := fun ⟨hc,hk⟩ => ⟨hc.const_smul c, (HasCompactSupport.smul_left (f := fun _ : E => c) hk)⟩

theorem compactC1_dirD (e : E) (f : compactC1 (E := E)) :
    dirD e f.val ∈ compactContinuous (E := E) := by
  have hf : ContDiff ℝ 1 f.val ∧ HasCompactSupport f.val := f.property
  exact ⟨(dirD_contDiff e f.val hf.1 (by norm_num : 0 + 1 ≤ (1 : WithTop ℕ∞))).continuous,
    hf.2.fderiv_apply ℝ e⟩

noncomputable def dirDTest (e : E) : compactC1 (E := E) →ₗ[ℝ] compactContinuous (E := E) where
  toFun f := ⟨dirD e f.val, compactC1_dirD e f⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    have hf : ContDiff ℝ 1 f.val ∧ HasCompactSupport f.val := f.property
    have hg : ContDiff ℝ 1 g.val ∧ HasCompactSupport g.val := g.property
    change fderiv ℝ (f.val + g.val) x e = fderiv ℝ f.val x e + fderiv ℝ g.val x e
    rw [fderiv_add (hf.1.differentiable (by norm_num) x) (hg.1.differentiable (by norm_num) x)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    have hf : ContDiff ℝ 1 f.val ∧ HasCompactSupport f.val := f.property
    change fderiv ℝ (c • f.val) x e = c * fderiv ℝ f.val x e
    rw [fderiv_const_smul (hf.1.differentiable (by norm_num) x)]
    rfl

noncomputable def embedCompactTest : compactC1 (E := E) →ₗ[ℝ] compactContinuous (E := E) where
  toFun f := ⟨f.val, (show ContDiff ℝ 1 f.val ∧ HasCompactSupport f.val from f.property).1.continuous,
    (show ContDiff ℝ 1 f.val ∧ HasCompactSupport f.val from f.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

omit [NormedSpace ℝ E] in
theorem compactContinuous_memLp (f : compactContinuous (E := E)) :
    MemLp f.val 2 μ := by
  have hf : Continuous f.val ∧ HasCompactSupport f.val := f.property
  exact hf.1.memLp_of_hasCompactSupport hf.2

noncomputable def compactContinuousLp : compactContinuous (E := E) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (compactContinuous_memLp f).toLp f.val
  map_add' f g := by
    exact MemLp.toLp_add (compactContinuous_memLp f) (compactContinuous_memLp g)
  map_smul' c f := by
    exact MemLp.toLp_const_smul c (compactContinuous_memLp f)

variable {I : Type*} [Fintype I]
noncomputable def testGradRaw (e : I → E) (f : compactC1 (E := E))
    (x : E) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i => dirD (e i) f.val x)

theorem testGrad_memLp (e : I → E) (f : compactC1 (E := E)) :
    MemLp (testGradRaw e f) 2 μ := by
  have hi (i : I) : Continuous (dirD (e i) f.val) ∧ HasCompactSupport (dirD (e i) f.val) :=
    compactC1_dirD (e i) f
  have hc : Continuous (testGradRaw e f) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (hi i).1)
  have hk : HasCompactSupport (testGradRaw e f) := by
    apply IsCompact.of_isClosed_subset (isCompact_iUnion fun i => (hi i).2) isClosed_closure
    unfold tsupport
    apply closure_minimal _ (isClosed_iUnion_of_finite fun i => isClosed_closure)
    intro x hx
    by_contra hout
    apply hx
    apply WithLp.ofLp_injective
    funext i
    change dirD (e i) f.val x = 0
    exact image_eq_zero_of_notMem_tsupport (fun hh => hout (Set.mem_iUnion.mpr ⟨i, hh⟩))
  exact hc.memLp_of_hasCompactSupport hk

noncomputable def testGradLp (e : I → E) :
    compactC1 (E := E) →ₗ[ℝ] Lp (EuclideanSpace ℝ I) 2 μ where
  toFun f := (testGrad_memLp e f).toLp (testGradRaw e f)
  map_add' f g := by
    have hfg : testGradRaw e (f+g) = testGradRaw e f + testGradRaw e g := by
      funext x
      apply WithLp.ofLp_injective
      funext i
      exact congrArg (fun a : compactContinuous (E := E) => a.val x) ((dirDTest (e i)).map_add f g)
    simp only [hfg]
    exact MemLp.toLp_add (testGrad_memLp e f) (testGrad_memLp e g)
  map_smul' c f := by
    have hcf : testGradRaw e (c • f) = c • testGradRaw e f := by
      funext x
      apply WithLp.ofLp_injective
      funext i
      exact congrArg (fun a : compactContinuous (E := E) => a.val x) ((dirDTest (e i)).map_smul c f)
    simp only [hcf]
    exact MemLp.toLp_const_smul c (testGrad_memLp e f)

noncomputable def testValueLp : compactC1 (E := E) →ₗ[ℝ] Lp ℝ 2 μ :=
  compactContinuousLp.comp embedCompactTest

theorem kinetic_weakResolvent_L2 (e : I → E) (s : ℝ) (hs : s ≠ 0) (f : Lp ℝ 2 μ) :
    ∃ a : WithLp 2 (Lp ℝ 2 μ × Lp (EuclideanSpace ℝ I) 2 μ),
      a ∈ (LinearMap.range (scaledEnergyGraph testValueLp (testGradLp e) s)).topologicalClosure ∧
      ∀ x : compactC1 (E := E),
        s * @inner ℝ _ _ a.fst (testValueLp x) + @inner ℝ _ _ a.snd (testGradLp e x) =
          @inner ℝ _ _ f (testValueLp x) :=
  weakResolvent_scaledTests testValueLp (testGradLp e) s hs f

noncomputable def gibbsMeasure (μ0 : Measure E) (V : E → ℝ) :=
  μ0.withDensity (fun x => ENNReal.ofReal (gibbsWeight V x))

omit [NormedSpace ℝ E] in
theorem gibbsMeasure_compact (V : E → ℝ) (hV : Continuous V) :
    IsFiniteMeasureOnCompacts (gibbsMeasure μ V) where
  lt_top_of_isCompact := by
    intro B hB
    have hc : Continuous (gibbsWeight V) := Real.continuous_exp.comp hV.neg
    obtain ⟨C, hC⟩ := hB.bddAbove_image hc.continuousOn
    rw [gibbsMeasure, withDensity_apply _ hB.isClosed.measurableSet]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C) ?_) ?_
    · filter_upwards [ae_restrict_mem hB.isClosed.measurableSet] with x hx
      exact ENNReal.ofReal_le_ofReal (hC ⟨x, hx, rfl⟩)
    · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.measure_lt_top

/-- Regularized weak existence in the actual Gibbs L² graph, with `a.fst = s • u`
and second component the gradient limit. The regularizing mass is `s²`. -/
theorem gibbs_kinetic_weakResolvent (V : E → ℝ) (hV : Continuous V) (e : I → E)
    (s : ℝ) (hs : s ≠ 0) (f : Lp ℝ 2 (gibbsMeasure μ V)) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact (μ := μ) V hV
    ∃ a : WithLp 2 (Lp ℝ 2 ν × Lp (EuclideanSpace ℝ I) 2 ν),
      a ∈ (LinearMap.range (scaledEnergyGraph testValueLp (testGradLp e) s)).topologicalClosure ∧
      ∀ x : compactC1 (E := E),
        s * @inner ℝ _ _ a.fst (testValueLp x) + @inner ℝ _ _ a.snd (testGradLp e x) =
          @inner ℝ _ _ f (testValueLp x) := by
  letI := gibbsMeasure_compact (μ := μ) V hV
  exact kinetic_weakResolvent_L2 e s hs f

#print axioms gibbs_kinetic_weakResolvent
#print axioms gibbsMeasure_compact
#print axioms kinetic_weakResolvent_L2
#print axioms compactC1_dirD
#print axioms dirDTest
#print axioms compactContinuousLp
end SignedTFIM
