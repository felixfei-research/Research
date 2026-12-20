import FBMRegressionFrameReadback

/-! Actual regression base and new slow innovation product; no density assumed. -/

noncomputable section
set_option maxHeartbeats 750000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

private theorem independent_sum_blocks {J K : Type*}
    (X : J ⊕ K → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (h : iIndepFun X μ) :
    IndepFun (fun ω (j : J) ↦ X (.inl j) ω) (fun ω (k : K) ↦ X (.inr k) ω) μ := by
  let M (j : J ⊕ K) : MeasurableSpace Ω := MeasurableSpace.comap (X j) inferInstance
  have hle (j : J ⊕ K) : M j ≤ _ := (hX j).comap_le
  have hI : iIndep M μ := h
  have hdis : Disjoint (Set.range (Sum.inl : J → J ⊕ K)) (Set.range (Sum.inr : K → J ⊕ K)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨j,rfl⟩ ⟨k,hk⟩
    exact Sum.inr_ne_inl hk
  have hProd := indep_iSup_of_disjoint hle hI hdis
  rw [iSup_range,iSup_range] at hProd
  change Indep (MeasurableSpace.comap (fun ω (j : J) ↦ X (.inl j) ω) inferInstance)
    (MeasurableSpace.comap (fun ω (k : K) ↦ X (.inr k) ω) inferInstance) μ
  simpa only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp] using hProd

/-- Both complete normalized fast lists and the old slow heads are jointly
independent of the two independent new slow innovations. -/
theorem actual_regression_base_innovation_product (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    μ.map (fun ω ↦ (regressionBaseSample μ G b H s ω,regressionInnovationSample μ G b H hs ω)) =
      (μ.map (regressionBaseSample μ G b H s)).prod (Measure.pi (fun _ : Bool ↦ gaussianReal 0 1)) := by
  let X (j : RegressionIndex ⊕ Bool) := isonormalSample μ G b (fullRegressionVector H hs j)
  have hX (j : RegressionIndex ⊕ Bool) : Measurable (X j) := measurable_isonormalSample μ G b _
  have h := independent_sum_blocks μ X hX (actual_slowInnovations_independent_all_endpoints μ G b H hs hN)
  have hp : IndepFun (regressionBaseSample μ G b H s) (regressionInnovationSample μ G b H hs) μ := h
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_regressionBaseSample μ G b H s).aemeasurable
    (measurable_regressionInnovationSample μ G b H hs).aemeasurable).1 hp
  have hd : μ.map (regressionInnovationSample μ G b H hs) = Measure.pi (fun _ : Bool ↦ gaussianReal 0 1) :=
    isonormal_orthonormal_finite_product μ G b
      ((fullRegressionVector_orthonormal H hs hN).comp Sum.inr Sum.inr_injective)
  rw [hd] at hmap
  exact hmap

def independentSlowNormals : Measure (Bool → ℝ) :=
  Measure.pi (fun _ : Bool ↦ gaussianReal 0 1)

def conditionalSlowMap (W : Bool → RegressionSample → ℝ) (v : Bool → ℝ) :
    RegressionSample × (Bool → ℝ) → RegressionSample × (Bool → ℝ) :=
  fun z ↦ (z.1, fun i ↦ W i z.1 + Real.sqrt (v i) * z.2 i)

theorem measurable_conditionalSlowMap {W : Bool → RegressionSample → ℝ}
    (hW : ∀ i, Measurable (W i)) (v : Bool → ℝ) :
    Measurable (conditionalSlowMap W v) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
    ((hW i).comp measurable_fst).add
      (((measurable_pi_apply i).comp measurable_snd).const_mul _))

def actualSlowHeadSample (H : PositiveHurst) (s : ℝ) (ω : Ω) : Bool → ℝ :=
  fun i ↦ isonormalSample μ G b (aggregateU H i s) ω

def regressionBaseLaw (H : PositiveHurst) (s : ℝ) : Measure RegressionSample :=
  μ.map (regressionBaseSample μ G b H s)

def actualSlowEndpointExtendedLaw (H : PositiveHurst) (s : ℝ) :
    Measure (RegressionSample × (Bool → ℝ)) :=
  μ.map (fun ω ↦ (regressionBaseSample μ G b H s ω,actualSlowHeadSample μ G b H s ω))

theorem actualSlowEndpointExtended_affineLaw (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ W : Bool → RegressionSample → ℝ, (∀ i, Measurable (W i)) ∧
      (∀ i, W i ∘ regressionBaseSample μ G b H s =ᵐ[μ]
        isonormalSample μ G b (regressionMeanVector H hs i)) ∧
      actualSlowEndpointExtendedLaw μ G b H s =
        ((regressionBaseLaw μ G b H s).prod independentSlowNormals).map
          (conditionalSlowMap W (fun i ↦ 1-regressionMeanVariance H hs i)) := by
  obtain ⟨W,hW,hPull,hEq⟩ := actual_slowEndpoint_conditional_representation μ G b H hs hN
  refine ⟨W,hW,hPull,?_⟩
  let F : Ω → (RegressionSample × (Bool → ℝ)) :=
    fun ω ↦ (regressionBaseSample μ G b H s ω,regressionInnovationSample μ G b H hs ω)
  let T := conditionalSlowMap W (fun i ↦ 1-regressionMeanVariance H hs i)
  have hmF : Measurable F := (measurable_regressionBaseSample μ G b H s).prodMk
    (measurable_regressionInnovationSample μ G b H hs)
  have hmT : Measurable T := measurable_conditionalSlowMap hW _
  have he : (fun ω ↦ (regressionBaseSample μ G b H s ω,actualSlowHeadSample μ G b H s ω)) =ᵐ[μ]
      T ∘ F := by
    filter_upwards [hEq] with ω hω
    exact Prod.ext rfl (funext hω)
  change μ.map (fun ω ↦ (regressionBaseSample μ G b H s ω,actualSlowHeadSample μ G b H s ω)) =
    ((regressionBaseLaw μ G b H s).prod independentSlowNormals).map T
  rw [Measure.map_congr he,← Measure.map_map hmT hmF]
  have hP : μ.map F = (regressionBaseLaw μ G b H s).prod independentSlowNormals :=
    actual_regression_base_innovation_product μ G b H hs hN
  rw [hP]

/-- The mean coordinate, under the actual base law, is itself exactly
Gaussian with the verified regression variance, no hypothesis on the
reference product having the same variance after thinning. -/
theorem actualSlowMean_marginal (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (i : Bool) {W : RegressionSample → ℝ} (hW : Measurable W)
    (hPull : W ∘ regressionBaseSample μ G b H s =ᵐ[μ]
      isonormalSample μ G b (regressionMeanVector H hs i)) :
    (regressionBaseLaw μ G b H s).map W =
      gaussianReal 0 ⟨regressionMeanVariance H hs i,sq_nonneg _⟩ := by
  rw [regressionBaseLaw,Measure.map_map hW (measurable_regressionBaseSample μ G b H s),
    Measure.map_congr hPull,isonormalSample_law]
  rfl

#print axioms actual_regression_base_innovation_product

#print axioms actualSlowEndpointExtended_affineLaw
#print axioms actualSlowMean_marginal

end PositiveHurstFBM
