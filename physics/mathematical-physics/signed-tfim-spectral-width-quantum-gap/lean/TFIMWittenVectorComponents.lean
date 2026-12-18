import TFIMWittenSourceUniqueness
namespace SignedTFIM
open MeasureTheory
open scoped InnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]
noncomputable def gradientRowCLM (i : I) :
    EuclideanSpace ℝ (I × I) →L[ℝ] EuclideanSpace ℝ I :=
  (show EuclideanSpace ℝ (I × I) →ₗ[ℝ] EuclideanSpace ℝ I from
    { toFun := fun q => WithLp.toLp 2 (fun j => q (i,j))
      map_add' := fun _ _ => by
        apply WithLp.ofLp_injective
        funext j
        rfl
      map_smul' := fun _ _ => by
        apply WithLp.ofLp_injective
        funext j
        rfl }).toContinuousLinearMap

noncomputable def gradientRowLp (μ : Measure E) (i : I) :
    Lp (EuclideanSpace ℝ (I × I)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ I) 2 μ :=
  (gradientRowCLM i).compLpL 2 μ

theorem vectorTestLp_component (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (i : I) (t : I → compactC1 (E := E)) :
    gradCoordLp μ i (vectorTestLp (μ := μ) t) = testValueLp (μ := μ) (t i) := by
  let F := fun (j : I) => embedCompactTest.comp (vectorTestCoord (X := E) j)
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (σ := RingHom.id ℝ) (PiLp.proj 2 (fun _ : I => ℝ) i) (vectorTestLp (μ := μ) t),
    (testCoordTuple_memLp (μ := μ) F t).coeFn_toLp,
    (compactContinuous_memLp (μ := μ) (embedCompactTest (t i))).coeFn_toLp] with x hx hy hz
  change (gradCoordLp μ i (vectorTestLp (μ := μ) t)) x =
      (PiLp.proj 2 (fun _ : I => ℝ) i) ((vectorTestLp (μ := μ) t) x) at hx
  change (vectorTestLp (μ := μ) t) x = testCoordTuple F t x at hy
  change (testValueLp (μ := μ) (t i)) x = (t i).val x at hz
  rw [hx,hy,hz]
  rfl

theorem vectorTestGradientLp_row (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (b : I → E) (i : I) (t : I → compactC1 (E := E)) :
    gradientRowLp μ i (vectorTestGradientLp (μ := μ) b t) = testGradLp (μ := μ) b (t i) := by
  let F := fun j : I × I => (dirDTest (b j.2)).comp (vectorTestCoord j.1)
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (σ := RingHom.id ℝ) (gradientRowCLM i) (vectorTestGradientLp (μ := μ) b t),
    (testCoordTuple_memLp (μ := μ) F t).coeFn_toLp,
    (testGrad_memLp (μ := μ) b (t i)).coeFn_toLp] with x hx hy hz
  change (gradientRowLp μ i (vectorTestGradientLp (μ := μ) b t)) x =
      gradientRowCLM i ((vectorTestGradientLp (μ := μ) b t) x) at hx
  change (vectorTestGradientLp (μ := μ) b t) x = testCoordTuple F t x at hy
  change (testGradLp (μ := μ) b (t i)) x = testGradRaw b (t i) x at hz
  rw [hx,hy,hz]
  apply WithLp.ofLp_injective
  funext j
  rfl
#print axioms vectorTestGradientLp_row

theorem vectorGibbsEnergy_row_closedGraph (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (b : I → E) (i : I) (z : vectorGibbsEnergyDomain (μ := μ) b) :
    WithLp.toLp 2 (gradCoordLp μ i z.val.fst,gradientRowLp μ i z.val.snd) ∈
      (LinearMap.range (scaledEnergyGraph (testValueLp (μ := μ)) (testGradLp (μ := μ) b) 1)).topologicalClosure := by
  let F := fun z : WithLp 2 (Lp (EuclideanSpace ℝ I) 2 μ × Lp (EuclideanSpace ℝ (I × I)) 2 μ) =>
    WithLp.toLp 2 (gradCoordLp μ i z.fst,gradientRowLp μ i z.snd)
  have hF : Continuous F := (WithLp.prod_continuous_toLp 2 _ _).comp
    (((gradCoordLp μ i).continuous.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _))).prodMk
      ((gradientRowLp μ i).continuous.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _))))
  let T := LinearMap.range (scaledEnergyGraph (testValueLp (μ := μ)) (testGradLp (μ := μ) b) 1)
  have hclosed : IsClosed (F ⁻¹' (T.topologicalClosure : Set _)) :=
    T.isClosed_topologicalClosure.preimage hF
  refine closure_minimal ?_ hclosed z.property
  rintro _ ⟨q,rfl⟩
  apply T.le_topologicalClosure
  refine ⟨q i,?_⟩
  change WithLp.toLp 2 ((1:ℝ) • testValueLp (μ := μ) (q i),testGradLp (μ := μ) b (q i)) =
    WithLp.toLp 2 (gradCoordLp μ i ((1:ℝ) • vectorTestLp (μ := μ) q),
      gradientRowLp μ i (vectorTestGradientLp (μ := μ) b q))
  rw [one_smul,one_smul,vectorTestLp_component,vectorTestGradientLp_row]

variable [FiniteDimensional ℝ E]
theorem vectorGibbsEnergy_row_generator (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    [μ.IsAddHaarMeasure] (V : E → ℝ) (hV : ContDiff ℝ 1 V) (b : I → E)
    (i : I) (ψ : E → ℝ) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ∀ z : vectorGibbsEnergyDomain (μ := ν) b,
      ⟪gradientRowLp ν i z.val.snd,testGradLp (μ := ν) b ⟨ψ,hψ.of_le (by norm_num),hc⟩⟫_ℝ =
        ⟪gradCoordLp ν i z.val.fst,
          compactContinuousLp (μ := ν) (generatorTest b V ψ hV hψ hc)⟫_ℝ := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  dsimp only
  intro z
  have H := gibbs_closedGraph_generator μ b V ψ hV hψ hc 1
    (WithLp.toLp 2 (gradCoordLp ν i z.val.fst,gradientRowLp ν i z.val.snd))
    (vectorGibbsEnergy_row_closedGraph ν b i z)
  simpa only [one_mul,WithLp.toLp_fst,WithLp.toLp_snd] using H

#print axioms vectorGibbsEnergy_row_generator

section Spike
variable [DecidableEq I]
def vectorSpike (i : I) (φ : compactC1 (E := E)) : I → compactC1 (E := E) :=
  fun j => if j=i then φ else 0

omit [FiniteDimensional ℝ E] [DecidableEq I] in
theorem vectorTestLp_ae (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (t : I → compactC1 (E := E)) :
    ∀ᵐ x ∂μ, (vectorTestLp (μ := μ) t) x = WithLp.toLp 2 (fun j => (t j).val x) :=
  (testCoordTuple_memLp (μ := μ) (fun j => embedCompactTest.comp (vectorTestCoord j)) t).coeFn_toLp

omit [FiniteDimensional ℝ E] [DecidableEq I] in
theorem vectorGradientLp_ae (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (b : I → E) (t : I → compactC1 (E := E)) :
    ∀ᵐ x ∂μ, (vectorTestGradientLp (μ := μ) b t) x =
      WithLp.toLp 2 (fun j : I × I => dirD (b j.2) (t j.1).val x) :=
  (testCoordTuple_memLp (μ := μ) (fun j : I × I => (dirDTest (b j.2)).comp (vectorTestCoord j.1)) t).coeFn_toLp

omit [FiniteDimensional ℝ E] in
theorem vectorSpike_testValue_inner (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (i : I) (φ : compactC1 (E := E)) (q : Lp (EuclideanSpace ℝ I) 2 μ) :
    ⟪q,vectorTestLp (μ := μ) (vectorSpike i φ)⟫_ℝ =
      ∫ x, (q x) i * φ.val x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vectorTestLp_ae μ (vectorSpike i φ)] with x hx
  rw [hx,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial]
  simp only [vectorSpike]
  have H (j : I) : (if j = i then φ else 0 : compactC1 (E := E)).val x * (q x) j =
      if j=i then φ.val x*(q x) i else 0 := by
    by_cases h : j=i
    · subst j; simp
    · simp [h]
  change (∑ j, (if j = i then φ else 0 : compactC1 (E := E)).val x * (q x) j) = _
  simp_rw [H]
  rw [Finset.sum_ite_eq']
  simp [mul_comm]

omit [FiniteDimensional ℝ E] in
theorem vectorSpike_testGradient_inner (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (i : I) (φ : compactC1 (E := E)) (b : I → E) (q : Lp (EuclideanSpace ℝ (I × I)) 2 μ) :
    ⟪q,vectorTestGradientLp (μ := μ) b (vectorSpike i φ)⟫_ℝ =
      ⟪gradientRowLp μ i q,testGradLp (μ := μ) b φ⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vectorGradientLp_ae μ b (vectorSpike i φ),
    ContinuousLinearMap.coeFn_compLpL (σ := RingHom.id ℝ) (gradientRowCLM i) q,
    (testGrad_memLp (μ := μ) b φ).coeFn_toLp] with x hx hy hz
  change (gradientRowLp μ i q) x = gradientRowCLM i (q x) at hy
  change (testGradLp (μ := μ) b φ) x = testGradRaw b φ x at hz
  rw [hx,hy,hz,EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial,
    testGradRaw,Fintype.sum_prod_type]
  have H (j k : I) :
      dirD (b k) (vectorSpike i φ j).val x * (q x) (j,k) =
        if j=i then dirD (b k) φ.val x*(q x) (i,k) else 0 := by
    by_cases e : j=i
    · subst j; simp [vectorSpike]
    · simp [vectorSpike,e,dirD]
  change (∑ j, ∑ k, dirD (b k) (vectorSpike i φ j).val x * (q x) (j,k)) =
    ∑ k, dirD (b k) φ.val x * (q x) (i,k)
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_ite_eq']
  simp
end Spike
#print axioms vectorSpike_testGradient_inner

theorem vectorRow_generator_integral
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) (b : I → E)
    (i : I) (ψ : E → ℝ) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ∀ z : vectorGibbsEnergyDomain (μ := ν) b,
      ⟪gradientRowLp ν i z.val.snd,testGradLp (μ := ν) b ⟨ψ,hψ.of_le (by norm_num),hc⟩⟫_ℝ =
        ∫ x, (z.val.fst x) i * gibbsGenerator b V ψ x ∂ν := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  dsimp only
  intro z
  rw [vectorGibbsEnergy_row_generator μ V hV b i ψ hψ hc z,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (σ := RingHom.id ℝ) (PiLp.proj 2 (fun _ : I => ℝ) i) z.val.fst,
    (compactContinuous_memLp (μ := ν) (generatorTest b V ψ hV hψ hc)).coeFn_toLp] with x hx hy
  change (gradCoordLp ν i z.val.fst) x = (z.val.fst x) i at hx
  change (compactContinuousLp (μ := ν) (generatorTest b V ψ hV hψ hc)) x =
      gibbsGenerator b V ψ x at hy
  rw [hx,hy,real_inner_comm]
  rfl

theorem vectorEnergy_weak_tested
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) (b : I → E) [DecidableEq I]
    (A : Lp (EuclideanSpace ℝ I) 2 (gibbsMeasure μ V) →L[ℝ] Lp (EuclideanSpace ℝ I) 2 (gibbsMeasure μ V))
    (f : Lp (EuclideanSpace ℝ I) 2 (gibbsMeasure μ V)) (mass : ℝ) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ∀ (z : vectorGibbsEnergyDomain (μ := ν) b),
      (∀ w : vectorGibbsEnergyDomain (μ := ν) b,
        ⟪z.val.snd,w.val.snd⟫_ℝ + ⟪A z.val.fst,w.val.fst⟫_ℝ +
          mass*⟪z.val.fst,w.val.fst⟫_ℝ = ⟪f,w.val.fst⟫_ℝ) →
      ∀ i (ψ : E → ℝ), ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∫ x, (z.val.fst x) i * gibbsGenerator b V ψ x ∂ν) +
          (∫ x, ((A z.val.fst) x) i * ψ x ∂ν) +
          mass * (∫ x, (z.val.fst x) i * ψ x ∂ν) = ∫ x, (f x) i * ψ x ∂ν := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  dsimp only
  intro z hz i ψ hψ hc
  let φ : compactC1 (E := E) := ⟨ψ,hψ.of_le (by norm_num),hc⟩
  let t := vectorSpike i φ
  let T := scaledEnergyGraph (vectorTestLp (μ := ν)) (vectorTestGradientLp (μ := ν) b) 1
  let w : vectorGibbsEnergyDomain (μ := ν) b := ⟨T t,
      (LinearMap.range T).le_topologicalClosure ⟨t,rfl⟩⟩
  have H := hz w
  change ⟪z.val.snd,vectorTestGradientLp (μ := ν) b (vectorSpike i φ)⟫_ℝ +
    ⟪A z.val.fst,(1:ℝ) • vectorTestLp (μ := ν) (vectorSpike i φ)⟫_ℝ +
    mass * ⟪z.val.fst,(1:ℝ) • vectorTestLp (μ := ν) (vectorSpike i φ)⟫_ℝ =
    ⟪f,(1:ℝ) • vectorTestLp (μ := ν) (vectorSpike i φ)⟫_ℝ at H
  simp only [one_smul] at H
  rw [vectorSpike_testGradient_inner,vectorRow_generator_integral μ V hV b i ψ hψ hc z] at H
  rw [vectorSpike_testValue_inner ν i φ (A z.val.fst),vectorSpike_testValue_inner ν i φ z.val.fst,
    vectorSpike_testValue_inner ν i φ f] at H
  exact H

#print axioms vectorEnergy_weak_tested
end SignedTFIM
