import TFIMDistributionalWitten
import TFIMActualWittenWeak
import TFIMTestDensity
import TFIMGibbsGradientClosure
namespace SignedTFIM
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

theorem adjD_compactC2 (V φ : E → ℝ) (u : E) (hV : ContDiff ℝ 3 V)
    (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ 2 (adjD V u φ) ∧ HasCompactSupport (adjD V u φ) := by
  change ContDiff ℝ 2 (fun x => dirD u V x * φ x - dirD u φ x) ∧
    HasCompactSupport (fun x => dirD u V x * φ x - dirD u φ x)
  exact ⟨((dirD_contDiff u V hV (m := 2) (by norm_num)).mul
    (hφ.of_le (by norm_num))).sub (dirD_contDiff u φ hφ (by norm_num)),
      hc.mul_left.sub (hc.fderiv_apply ℝ u)⟩

theorem gibbsGenerator_compactC1 (b : I → E) (V φ : E → ℝ) (hV : ContDiff ℝ 2 V)
    (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ 1 (gibbsGenerator b V φ) ∧ HasCompactSupport (gibbsGenerator b V φ) := by
  unfold gibbsGenerator
  constructor
  · apply ContDiff.sum
    intro i _
    exact ((dirD_contDiff (b i) V hV (m := 1) (by norm_num)).mul
      ((dirD_contDiff (b i) φ hφ (m := 2) (by norm_num)).of_le (by norm_num))).sub
      (dirD_contDiff (b i) _ (dirD_contDiff (b i) φ hφ (m := 2) (by norm_num)) (by norm_num))
  · classical
    let f (i : I) := fun x => dirD (b i) V x*dirD (b i) φ x-dirD (b i) (dirD (b i) φ) x
    have H (s : Finset I) : HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
      induction s using Finset.induction_on with
      | empty => simp [HasCompactSupport, tsupport, Function.support]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hc.fderiv_apply ℝ (b a)).mul_left.sub
          ((hc.fderiv_apply ℝ (b a)).fderiv_apply ℝ (b a))).add ih
    exact H Finset.univ

#print axioms adjD_compactC2
#print axioms gibbsGenerator_compactC1

open MeasureTheory
open scoped InnerProductSpace
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def generatorTest (b : I → E) (V ψ : E → ℝ)
    (hV : ContDiff ℝ 1 V) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    compactContinuous (E := E) := by
  refine ⟨gibbsGenerator b V ψ, ?_, ?_⟩
  · unfold gibbsGenerator
    exact continuous_finset_sum _ (fun i _ =>
      ((dirD_contDiff (b i) V hV (m := 0) (by norm_num)).continuous.mul
        (dirD_contDiff (b i) ψ hψ (m := 1) (by norm_num)).continuous).sub
        (dirD_contDiff (b i) _ (dirD_contDiff (b i) ψ hψ (m := 1) (by norm_num))
          (m := 0) (by norm_num)).continuous)
  · classical
    unfold gibbsGenerator
    let f (i : I) := fun x => dirD (b i) V x*dirD (b i) ψ x-dirD (b i) (dirD (b i) ψ) x
    have H (s : Finset I) : HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
      induction s using Finset.induction_on with
      | empty => simp [HasCompactSupport, tsupport, Function.support]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hc.fderiv_apply ℝ (b a)).mul_left.sub
          ((hc.fderiv_apply ℝ (b a)).fderiv_apply ℝ (b a))).add ih
    exact H Finset.univ

omit [FiniteDimensional ℝ E] in
theorem compactGradientInnerLp (ν : Measure E) [IsFiniteMeasureOnCompacts ν] (b : I → E)
    (f g : compactC1 (E := E)) :
    ⟪testGradLp (μ := ν) b f, testGradLp (μ := ν) b g⟫_ℝ =
      ∫ x, ∑ i, dirD (b i) f.val x * dirD (b i) g.val x ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(testGrad_memLp (μ := ν) b f).coeFn_toLp, (testGrad_memLp (μ := ν) b g).coeFn_toLp] with x hf hg
  change ⟪((testGrad_memLp (μ := ν) b f).toLp (testGradRaw b f)) x,
    ((testGrad_memLp (μ := ν) b g).toLp (testGradRaw b g)) x⟫_ℝ = _
  rw [hf,hg,EuclideanSpace.inner_eq_star_dotProduct]
  simp [testGradRaw, dotProduct, mul_comm]

theorem gibbs_compactGenerator_inner
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (V ψ : E → ℝ) (hV : ContDiff ℝ 1 V)
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) (g : compactC1 (E := E)) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ⟪testGradLp (μ := ν) b g, testGradLp (μ := ν) b ⟨ψ, hψ.of_le (by norm_num), hc⟩⟫_ℝ =
      ⟪testValueLp (μ := ν) g, compactContinuousLp (μ := ν) (generatorTest b V ψ hV hψ hc)⟫_ℝ := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  have H : ⟪testGradLp (μ := ν) b g, testGradLp (μ := ν) b ⟨ψ, hψ.of_le (by norm_num), hc⟩⟫_ℝ =
      ∫ x, ∑ i, dirD (b i) g.val x * dirD (b i) ψ x ∂ν := compactGradientInnerLp ν b _ _
  change ⟪testGradLp (μ := ν) b g, testGradLp (μ := ν) b ⟨ψ, hψ.of_le (by norm_num), hc⟩⟫_ℝ =
      ⟪compactContinuousLp (μ := ν) (embedCompactTest g),
       compactContinuousLp (μ := ν) (generatorTest b V ψ hV hψ hc)⟫_ℝ
  rw [H, compactInnerLp]
  change (∫ x, ∑ i, dirD (b i) g.val x * dirD (b i) ψ x ∂ν) =
    ∫ x, g.val x * gibbsGenerator b V ψ x ∂ν
  rw [gibbs_integral_eq _ _ _ hV.continuous,gibbs_integral_eq _ _ _ hV.continuous]
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum]
  · exact (gibbsGenerator_energy_compact μ b V g.val ψ (hV.of_le (by norm_num))
      g.property.1 (hψ.of_le (by norm_num)) g.property.2).symm
  · intro i _
    have hf := compactC1_dirD (b i) g
    have hg := compactC1_dirD (b i) (⟨ψ, hψ.of_le (by norm_num), hc⟩ : compactC1 (E := E))
    exact ((hf.1.mul hg.1).mul (Real.continuous_exp.comp hV.continuous.neg)).integrable_of_hasCompactSupport
      hf.2.mul_right.mul_right

#print axioms gibbs_compactGenerator_inner

/-- The scalar generator identity extends by continuity to the actual closed Gibbs
gradient graph. This tests against compact C² functions, including adjoints of C³ tests. -/
theorem gibbs_closedGraph_generator
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (V ψ : E → ℝ) (hV : ContDiff ℝ 1 V)
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) (s : ℝ) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ∀ a ∈ (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
        (testGradLp (μ := ν) b) s)).topologicalClosure,
      s * ⟪a.snd, testGradLp (μ := ν) b ⟨ψ,hψ.of_le (by norm_num),hc⟩⟫_ℝ =
        ⟪a.fst, compactContinuousLp (μ := ν) (generatorTest b V ψ hV hψ hc)⟫_ℝ := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  let T := scaledEnergyGraph (testValueLp (μ := ν)) (testGradLp (μ := ν) b) s
  let G := testGradLp (μ := ν) b (⟨ψ,hψ.of_le (by norm_num),hc⟩ : compactC1 (E := E))
  let L := compactContinuousLp (μ := ν) (generatorTest b V ψ hV hψ hc)
  dsimp only
  intro a ha
  have hclosed : IsClosed {y : WithLp 2 (Lp ℝ 2 ν × Lp (EuclideanSpace ℝ I) 2 ν) |
      s * ⟪y.snd,G⟫_ℝ = ⟪y.fst,L⟫_ℝ} :=
    isClosed_eq (continuous_const.mul ((continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).inner continuous_const))
      ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).inner continuous_const)
  have hle : (LinearMap.range T : Set (WithLp 2 (Lp ℝ 2 ν × Lp (EuclideanSpace ℝ I) 2 ν))) ⊆
      {y | s * ⟪y.snd,G⟫_ℝ = ⟪y.fst,L⟫_ℝ} := by
    rintro _ ⟨x,rfl⟩
    change s * ⟪testGradLp (μ := ν) b x,G⟫_ℝ =
      ⟪s • testValueLp (μ := ν) x,L⟫_ℝ
    rw [real_inner_smul_left]
    congr 1
    exact gibbs_compactGenerator_inner μ b V ψ hV hψ hc x
  exact closure_minimal hle hclosed ha

#print axioms gibbs_closedGraph_generator

/-- Existence in the actual closed Gibbs gradient graph with a tested scalar
resolvent equation in generator form, for all compact C² tests. -/
theorem gibbs_closedGraph_generator_resolvent
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) (s : ℝ) (hs : s ≠ 0)
    (f : Lp ℝ 2 (gibbsMeasure μ V)) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ∃ a : WithLp 2 (Lp ℝ 2 ν × Lp (EuclideanSpace ℝ I) 2 ν),
      a ∈ (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
        (testGradLp (μ := ν) b) s)).topologicalClosure ∧
      (∀ τ : compactC1 (E := E),
        s * ⟪a.fst,testValueLp (μ := ν) τ⟫_ℝ + ⟪a.snd,testGradLp (μ := ν) b τ⟫_ℝ =
          ⟪f,testValueLp (μ := ν) τ⟫_ℝ) ∧
      ∀ (ψ : E → ℝ) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ),
        let test := testValueLp (μ := ν) (⟨ψ,hψ.of_le (by norm_num),hc⟩ : compactC1 (E := E))
        s * ⟪a.fst, test⟫_ℝ +
          s⁻¹ * ⟪a.fst,compactContinuousLp (μ := ν) (generatorTest b V ψ hV hψ hc)⟫_ℝ =
          ⟪f,test⟫_ℝ := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  obtain ⟨a,ha,H⟩ := gibbs_kinetic_weakResolvent (μ := μ) V hV.continuous b s hs f
  refine ⟨a,ha,H,?_⟩
  intro ψ hψ hc
  have Hgen := gibbs_closedGraph_generator μ b V ψ hV hψ hc s a ha
  rw [← Hgen, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  exact H ⟨ψ,hψ.of_le (by norm_num),hc⟩

#print axioms gibbs_closedGraph_generator_resolvent

theorem gibbs_closedGraph_coordinateAdjoint
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) (s : ℝ) (i : I)
    (φ : compactC1 (E := E)) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ∀ a ∈ (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
        (testGradLp (μ := ν) b) s)).topologicalClosure,
      s * ⟪testValueLp (μ := ν) φ,gradCoordLp ν i a.snd⟫_ℝ =
        ⟪compactContinuousLp (μ := ν) (formalAdjointTest V hV (b i) φ),a.fst⟫_ℝ := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  dsimp only
  intro a ha
  let F := fun a : WithLp 2 (Lp ℝ 2 ν × Lp (EuclideanSpace ℝ I) 2 ν) =>
      WithLp.toLp 2 (a.fst, gradCoordLp ν i a.snd)
  have hF : Continuous F := (WithLp.prod_continuous_toLp 2 _ _).comp
    ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).prodMk
      ((gradCoordLp ν i).continuous.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _))))
  let T := LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
      ((compactContinuousLp (μ := ν)).comp (dirDTest (b i))) s)
  have hclose : F a ∈ T.topologicalClosure := by
    have hinter : IsClosed (F ⁻¹' (T.topologicalClosure : Set _)) :=
      T.isClosed_topologicalClosure.preimage hF
    refine closure_minimal ?_ hinter ha
    rintro _ ⟨g,rfl⟩
    apply T.le_topologicalClosure
    refine ⟨g,?_⟩
    change WithLp.toLp 2 (s • testValueLp (μ := ν) g,compactContinuousLp (μ := ν) (dirDTest (b i) g)) =
      WithLp.toLp 2 (s • testValueLp (μ := ν) g,gradCoordLp ν i (testGradLp b g))
    rw [gradCoordLp_test]
  exact gibbs_closedGraph_directionalAdjoint μ V hV (b i) φ s (F a) hclose

#print axioms gibbs_closedGraph_coordinateAdjoint

theorem actualGaussianPotential_contDiff_all {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (finiteTFIMGaussianPotential (M := M) P B h δ) := by
  rw [show finiteTFIMGaussianPotential (M := M) P B h δ =
    fun y => quadratic (sameTimeOperator P) (fun j => y j)/2 -
      ∑ i : N, Real.log (gaussianSitePartition B h δ (fun j => y j) i) from
      funext (finiteTFIMGaussianPotential_siteForm P B h δ)]
  have hq : ContDiff ℝ n (fun y : EuclideanSpace ℝ (N × ZMod M) => quadratic (sameTimeOperator P) (fun j => y j)) := by
    unfold quadratic
    fun_prop
  apply (hq.div_const 2).sub
  apply ContDiff.sum
  intro i _
  simp_rw [gaussianSitePartition_affine B h δ i]
  apply ContDiff.log _ (fun x => (affineSpinZ_pos _ _ x).ne')
  unfold affineSpinZ affineSpinWeight
  exact ContDiff.sum (fun j _ => (contDiff_const.add ((innerSL ℝ _).contDiff (n := n))).exp)

#print axioms actualGaussianPotential_contDiff_all
end SignedTFIM
