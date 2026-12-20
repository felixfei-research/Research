import FBMFastPrefixConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Constructions.Projective

/-!
The complete countably infinite two-list fast OU endpoint block:
a genuine measurable, strictly positive L² likelihood relative to the
actual independent standardized reference. Every finite rectangle
is read back through its exact Gaussian densities; uniqueness of projective
limits identifies the actual countable product law, not just prefix moments.
The two slow aggregating rows are not part of this statement.
-/

noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def fastReferenceCylinder (H : PositiveHurst) (s : ℝ) (T : Finset FastDiagonalIndex)
    (A : FastDiagonalIndex → Set ℝ) : Set Ω :=
  ⋂ k : T, fastGaussianReference μ G b H s k ⁻¹' A k

def fastActualCylinder (H : PositiveHurst) (s : ℝ) (T : Finset FastDiagonalIndex)
    (A : FastDiagonalIndex → Set ℝ) : Set Ω :=
  ⋂ k : T, fastGaussianDiagonal μ G b H s k ⁻¹' A k

theorem measurableSet_fastReferenceCylinder (H : PositiveHurst) (s : ℝ) (T : Finset FastDiagonalIndex)
    {A : FastDiagonalIndex → Set ℝ} (hA : ∀ k ∈ T, MeasurableSet (A k)) :
    MeasurableSet (fastReferenceCylinder μ G b H s T A) :=
  MeasurableSet.iInter fun k : T ↦ (hA k k.2).preimage (measurable_isonormalSample μ G b _)

private theorem fastGaussianDiagonal_exactVariance (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (k : FastDiagonalIndex) :
    μ.map (fastGaussianDiagonal μ G b H s k) =
      gaussianReal 0 ⟨fastDiagVariance H s k,(fastDiagVariance_pos H hs k).le⟩ := by
  rw [fastGaussianDiagonal,isonormalSample_law]
  exact congrArg (gaussianReal 0) (Subtype.ext (fastDiagVector_norm_sq H hs.le k))

theorem fastGaussianDiagonal_law (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (k : FastDiagonalIndex) :
    μ.map (fastGaussianDiagonal μ G b H s k) =
      (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (fastModeLikelihood H s k x)) := by
  rw [fastGaussianDiagonal_exactVariance μ G b H hs k]
  have ha : 0 < (fastDiagVariance H s k)⁻¹ := inv_pos.mpr (fastDiagVariance_pos H hs k)
  simpa only [inv_inv,fastModeLikelihood] using (precisionLikelihood_withDensity ha).symm

private theorem integral_modeIndicator_eq_actual (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (k : FastDiagonalIndex) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫ x, A.indicator (fastModeLikelihood H s k) x ∂(gaussianReal 0 1)) =
      (μ (fastGaussianDiagonal μ G b H s k ⁻¹' A)).toReal := by
  let γ := gaussianReal 0 1
  let f := fastModeLikelihood H s k
  have h1 : (∫ x, f x ∂γ) = 1 := by
    simpa only [fastModeMoment,f,γ,Real.rpow_one] using fastModeMoment_one H hs k
  have hf : Integrable f γ := by
    by_contra h
    rw [integral_undef h] at h1
    norm_num at h1
  have hf' : Integrable f (γ.restrict A) := hf.restrict
  have hf₀ : 0 ≤ᵐ[γ.restrict A] f := ae_of_all _ (fun x ↦ (fastModeLikelihood_pos H hs k x).le)
  have hm : Measurable (fastGaussianDiagonal μ G b H s k) :=
    measurable_isonormalSample μ G b _
  rw [integral_indicator hA,
    ← Measure.map_apply hm hA, fastGaussianDiagonal_law μ G b H hs,
    withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hf' hf₀,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hf₀)]

private theorem integral_fastReference_finset_functions
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (T : Finset FastDiagonalIndex)
    (F : FastDiagonalIndex → ℝ → ℝ) (hF : ∀ k, Measurable (F k)) :
    (∫ ω, ∏ k ∈ T, F k (fastGaussianReference μ G b H s k ω) ∂μ) =
      ∏ k ∈ T, ∫ x, F k x ∂(gaussianReal 0 1) := by
  classical
  let X (k : T) := fastGaussianReference μ G b H s k
  let L (k : T) := F k
  have hX : iIndepFun X μ := (fastGaussianReference_indep μ G b H hs).precomp Subtype.coe_injective
  have hXm (k : T) : Measurable (X k) := measurable_isonormalSample μ G b _
  have hLm (k : T) : Measurable (L k) := hF k
  have hProd := hX.integral_fun_prod_comp (fun k ↦ (hXm k).aemeasurable)
    (fun k ↦ (hLm k).aestronglyMeasurable)
  have hAttach (ω : Ω) :
      (∏ k : T, L k (X k ω)) = ∏ k ∈ T, F k (fastGaussianReference μ G b H s k ω) := by
    simpa only [Finset.attach_eq_univ] using
      (Finset.prod_attach T (fun k ↦ F k (fastGaussianReference μ G b H s k ω)))
  have hi (k : T) : (∫ ω, L k (X k ω) ∂μ) = ∫ x, F k x ∂(gaussianReal 0 1) := by
    rw [← integral_map (hXm k).aemeasurable (hLm k).aestronglyMeasurable]
    change (∫ x, L k x ∂μ.map (fastGaussianReference μ G b H s k)) = _
    rw [fastGaussianReference_law μ G b H hs]
  simp_rw [hAttach,hi] at hProd
  exact hProd.trans (by simpa only [Finset.attach_eq_univ] using
    (Finset.prod_attach T (fun k ↦ ∫ x, F k x ∂(gaussianReal 0 1))))

theorem fast_prefix_cylinder_readback (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    {N : ℕ} {T : Finset FastDiagonalIndex} (hT : T ⊆ fastPrefix N)
    {A : FastDiagonalIndex → Set ℝ} (hA : ∀ k ∈ T, MeasurableSet (A k)) :
    (∫ ω in fastReferenceCylinder μ G b H s T A, fastLikelihoodPrefix μ G b H s N ω ∂μ) =
      (μ (fastActualCylinder μ G b H s T A)).toReal := by
  classical
  let F (k : FastDiagonalIndex) :=
    if k ∈ T then (A k).indicator (fastModeLikelihood H s k) else fastModeLikelihood H s k
  have hF (k : FastDiagonalIndex) : Measurable (F k) := by
    have hm : Measurable (fastModeLikelihood H s k) := measurable_precisionLikelihood _
    by_cases hk : k ∈ T
    · simpa only [F,hk,if_true] using hm.indicator (hA k hk)
    · simpa only [F,hk,if_false] using hm
  have hI (ω : Ω) :
      (fastReferenceCylinder μ G b H s T A).indicator (fastLikelihoodPrefix μ G b H s N) ω =
        ∏ k ∈ fastPrefix N, F k (fastGaussianReference μ G b H s k ω) := by
    by_cases hω : ω ∈ fastReferenceCylinder μ G b H s T A
    · rw [Set.indicator_of_mem hω]
      apply Finset.prod_congr rfl
      intro k hk
      by_cases h : k ∈ T
      · have hmem : fastGaussianReference μ G b H s k ω ∈ A k :=
          Set.mem_iInter.mp hω ⟨k,h⟩
        simp only [F,h,if_true,Set.indicator_of_mem hmem]
      · simp only [F,h,if_false]
    · have hbad : ∃ k : T, fastGaussianReference μ G b H s k ω ∉ A k := by
        simpa only [fastReferenceCylinder,Set.mem_iInter,not_forall,Set.mem_preimage] using hω
      obtain ⟨k,hk⟩ := hbad
      rw [Set.indicator_of_notMem hω]
      symm
      refine Finset.prod_eq_zero (hT k.2) ?_
      simp only [F,k.2,if_true,Set.indicator_of_notMem hk]
  rw [← integral_indicator (measurableSet_fastReferenceCylinder μ G b H s T hA)]
  simp_rw [hI]
  rw [integral_fastReference_finset_functions μ G b H hs (fastPrefix N) F hF]
  have hD (k : FastDiagonalIndex) (hk : k ∈ T) :
      (∫ x, F k x ∂(gaussianReal 0 1)) =
        (μ (fastGaussianDiagonal μ G b H s k ⁻¹' A k)).toReal := by
    simpa only [F,hk,if_true] using integral_modeIndicator_eq_actual μ G b H hs k (hA k hk)
  have hO (k : FastDiagonalIndex) (hk : k ∉ T) :
      (∫ x, F k x ∂(gaussianReal 0 1)) = 1 := by
    simpa only [F,hk,if_false,fastModeMoment,Real.rpow_one] using fastModeMoment_one H hs k
  have hC : fastActualCylinder μ G b H s T A =
      ⋂ k ∈ T, fastGaussianDiagonal μ G b H s k ⁻¹' A k := by
    ext ω
    simp only [fastActualCylinder,Set.mem_iInter,Set.mem_preimage]
    exact ⟨fun h k hk ↦ h ⟨k,hk⟩,fun h k ↦ h k k.2⟩
  rw [hC, (fastGaussianDiagonal_indep μ G b H hs).measure_inter_preimage_eq_mul T hA,
    ENNReal.toReal_prod,
    ← Finset.prod_sdiff (f := fun k ↦ ∫ x, F k x ∂(gaussianReal 0 1)) hT]
  have hTail : (∏ k ∈ fastPrefix N \ T, ∫ x, F k x ∂(gaussianReal 0 1)) = 1 :=
    Finset.prod_eq_one (fun k hk ↦ hO k (Finset.mem_sdiff.mp hk).2)
  rw [hTail,one_mul]
  exact Finset.prod_congr rfl hD

abbrev FastCoordinateSpace := FastDiagonalIndex → ℝ

def fastEndpointReferenceMap (H : PositiveHurst) (s : ℝ) (ω : Ω) : FastCoordinateSpace :=
  fun k ↦ fastGaussianReference μ G b H s k ω

def fastEndpointActualMap (H : PositiveHurst) (s : ℝ) (ω : Ω) : FastCoordinateSpace :=
  fun k ↦ fastGaussianDiagonal μ G b H s k ω

theorem measurable_fastEndpointReferenceMap (H : PositiveHurst) (s : ℝ) :
    Measurable (fastEndpointReferenceMap μ G b H s) :=
  measurable_pi_iff.mpr (fun _ ↦ measurable_isonormalSample μ G b _)

theorem measurable_fastEndpointActualMap (H : PositiveHurst) (s : ℝ) :
    Measurable (fastEndpointActualMap μ G b H s) :=
  measurable_pi_iff.mpr (fun _ ↦ measurable_isonormalSample μ G b _)

def fastEndpointReferenceLaw (H : PositiveHurst) (s : ℝ) : Measure FastCoordinateSpace :=
  μ.map (fastEndpointReferenceMap μ G b H s)

def fastEndpointActualLaw (H : PositiveHurst) (s : ℝ) : Measure FastCoordinateSpace :=
  μ.map (fastEndpointActualMap μ G b H s)

def fastCoordinatePrefix (H : PositiveHurst) (s : ℝ) (N : ℕ) (x : FastCoordinateSpace) : ℝ :=
  ∏ k ∈ fastPrefix N, fastModeLikelihood H s k (x k)

theorem measurable_fastCoordinatePrefix (H : PositiveHurst) (s : ℝ) (N : ℕ) :
    Measurable (fastCoordinatePrefix H s N) :=
  (fastPrefix N).measurable_fun_prod (fun _ _ ↦ (measurable_precisionLikelihood _).comp (measurable_pi_apply _))

private theorem actual_fastLikelihood_on_coords (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ w : FastCoordinateSpace → ℝ, Measurable w ∧
      ∃ P : Lp ℝ 2 μ,
        Tendsto (fastLikelihoodPrefixLp μ G b H hs hN) atTop (𝓝 P) ∧
        (∀ᵐ ω ∂μ, 0 < P ω) ∧
        w ∘ fastEndpointReferenceMap μ G b H s =ᵐ[μ] P := by
  obtain ⟨P,hP,hpos⟩ := actual_fastLikelihood_positive_L2 μ G b H hs hN
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hP).exists_seq_tendsto_ae'
  let w (x : FastCoordinateSpace) := Filter.limsup (fun j ↦ fastCoordinatePrefix H s (n j) x) atTop
  refine ⟨w,Measurable.limsup (fun j ↦ measurable_fastCoordinatePrefix H s (n j)),P,hP,hpos,?_⟩
  have hAE (j : ℕ) :
      fastLikelihoodPrefixLp μ G b H hs hN (n j) =ᵐ[μ] fastLikelihoodPrefix μ G b H s (n j) :=
    (fastLikelihood_memLp μ G b H hs hN (n j)).coeFn_toLp
  filter_upwards [hn,ae_all_iff.mpr hAE] with ω ht he
  have hT : Tendsto (fun j ↦ fastCoordinatePrefix H s (n j) (fastEndpointReferenceMap μ G b H s ω))
      atTop (𝓝 (P ω)) :=
    (tendsto_congr' (Eventually.of_forall he)).1 ht
  exact hT.limsup_eq

private theorem fastPrefix_setIntegral_tendsto (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) {P : Lp ℝ 2 μ}
    (hP : Tendsto (fastLikelihoodPrefixLp μ G b H hs hN) atTop (𝓝 P))
    {C : Set Ω} (hC : MeasurableSet C) :
    Tendsto (fun N ↦ ∫ ω in C, fastLikelihoodPrefix μ G b H s N ω ∂μ) atTop
      (𝓝 (∫ ω in C, P ω ∂μ)) := by
  let g : Lp ℝ 2 μ := indicatorConstLp 2 hC (measure_ne_top μ C) 1
  have hg : (g : Ω → ℝ) =ᵐ[μ] C.indicator (fun _ ↦ 1) :=
    indicatorConstLp_coeFn
  have hread (Z : Lp ℝ 2 μ) : ⟪g,Z⟫_ℝ = ∫ ω in C, Z ω ∂μ := by
    rw [realL2_inner_integral, ← integral_indicator hC]
    apply integral_congr_ae
    filter_upwards [hg] with ω he
    rw [he]
    by_cases hω : ω ∈ C <;> simp [hω]
  have ht := (innerSL ℝ g).continuous.continuousAt.tendsto.comp hP
  have hEq (N : ℕ) : ⟪g,fastLikelihoodPrefixLp μ G b H hs hN N⟫_ℝ =
      ∫ ω in C, fastLikelihoodPrefix μ G b H s N ω ∂μ := by
    rw [hread]
    exact integral_congr_ae (ae_restrict_of_ae (fastLikelihood_memLp μ G b H hs hN N).coeFn_toLp)
  change Tendsto (fun N ↦ ⟪g,fastLikelihoodPrefixLp μ G b H hs hN N⟫_ℝ) atTop (𝓝 ⟪g,P⟫_ℝ) at ht
  rw [hread P] at ht
  exact (tendsto_congr' (Eventually.of_forall hEq)).1 ht

private theorem actual_fastCylinder_limit_readback (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) {P : Lp ℝ 2 μ}
    (hP : Tendsto (fastLikelihoodPrefixLp μ G b H hs hN) atTop (𝓝 P))
    (T : Finset FastDiagonalIndex) {A : FastDiagonalIndex → Set ℝ}
    (hA : ∀ k ∈ T, MeasurableSet (A k)) :
    (∫ ω in fastReferenceCylinder μ G b H s T A, P ω ∂μ) =
      (μ (fastActualCylinder μ G b H s T A)).toReal := by
  let N₀ := T.sup (fun k ↦ k.2.2) + 1
  have hT : T ⊆ fastPrefix N₀ := by
    intro k hk
    simp only [fastPrefix,Finset.mem_product,Finset.mem_univ,Finset.mem_range,true_and]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun k ↦ k.2.2) hk)
  have hEq : ∀ᶠ N : ℕ in atTop,
      (∫ ω in fastReferenceCylinder μ G b H s T A, fastLikelihoodPrefix μ G b H s N ω ∂μ) =
      (μ (fastActualCylinder μ G b H s T A)).toReal :=
    (eventually_ge_atTop N₀).mono fun N hN' ↦
      fast_prefix_cylinder_readback μ G b H hs (hT.trans (fastPrefix_mono hN')) hA
  exact tendsto_nhds_unique
    (fastPrefix_setIntegral_tendsto μ G b H hs hN hP (measurableSet_fastReferenceCylinder μ G b H s T hA))
    ((tendsto_congr' hEq).2 tendsto_const_nhds)

theorem fastEndpointBlock_positive_L2_density (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ w : FastCoordinateSpace → ℝ, Measurable w ∧
      MemLp w 2 (fastEndpointReferenceLaw μ G b H s) ∧
      (∀ᵐ x ∂fastEndpointReferenceLaw μ G b H s, 0 < w x) ∧
      fastEndpointActualLaw μ G b H s =
        (fastEndpointReferenceLaw μ G b H s).withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
  obtain ⟨w,hw,P,hP,hpos,hPull⟩ := actual_fastLikelihood_on_coords μ G b H hs hN
  let F := fastEndpointReferenceMap μ G b H s
  let G' := fastEndpointActualMap μ G b H s
  let m := fastEndpointReferenceLaw μ G b H s
  let n := fastEndpointActualLaw μ G b H s
  let d := m.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hF : Measurable F := measurable_fastEndpointReferenceMap μ G b H s
  have hG : Measurable G' := measurable_fastEndpointActualMap μ G b H s
  have hmLp : MemLp w 2 m := by
    change MemLp w 2 (μ.map F)
    exact (memLp_map_measure_iff hw.aestronglyMeasurable hF.aemeasurable).2
      ((memLp_congr_ae hPull).2 (Lp.memLp P))
  have hmPos : ∀ᵐ x ∂m, 0 < w x := by
    change ∀ᵐ x ∂μ.map F, 0 < w x
    refine (ae_map_iff hF.aemeasurable (measurableSet_lt measurable_const hw)).2 ?_
    filter_upwards [hPull,hpos] with ω he hp
    change w (F ω) = P ω at he
    rw [he]
    exact hp
  refine ⟨w,hw,hmLp,hmPos,?_⟩
  change n = d
  have hEval (C : Set FastCoordinateSpace) (hC : MeasurableSet C) :
      d C = ENNReal.ofReal (∫ ω in F ⁻¹' C, P ω ∂μ) := by
    rw [show d C = (μ.map F).withDensity (fun x ↦ ENNReal.ofReal (w x)) C from rfl,
      withDensity_apply _ hC,Measure.restrict_map hF hC,
      lintegral_map hw.ennreal_ofReal hF]
    have he : (fun ω ↦ ENNReal.ofReal (w (F ω))) =ᵐ[μ.restrict (F ⁻¹' C)]
        (fun ω ↦ ENNReal.ofReal (P ω)) :=
      ae_restrict_of_ae (hPull.fun_comp ENNReal.ofReal)
    rw [lintegral_congr_ae he]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp P).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).restrict
      (ae_restrict_of_ae (hpos.mono fun _ h ↦ h.le))).symm
  have hCyl (T : Finset FastDiagonalIndex) (A : T → Set ℝ) (hA : ∀ j, MeasurableSet (A j)) :
      d (T.restrict ⁻¹' Set.univ.pi A) = n (T.restrict ⁻¹' Set.univ.pi A) := by
    classical
    let B (k : FastDiagonalIndex) : Set ℝ := if h : k ∈ T then A ⟨k,h⟩ else Set.univ
    have hB (k : FastDiagonalIndex) (hk : k ∈ T) : MeasurableSet (B k) := by
      simp only [B,hk,dif_pos]
      exact hA ⟨k,hk⟩
    have hRA : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
    have hR : Measurable (T.restrict (π := fun _ : FastDiagonalIndex ↦ ℝ)) :=
      T.measurable_restrict
    have hC : MeasurableSet ((T.restrict (π := fun _ : FastDiagonalIndex ↦ ℝ)) ⁻¹' Set.univ.pi A) :=
      hR hRA
    have hCref : F ⁻¹' (T.restrict ⁻¹' Set.univ.pi A) = fastReferenceCylinder μ G b H s T B := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,fastReferenceCylinder,
        Set.mem_iInter,F,fastEndpointReferenceMap,Finset.restrict_def,B]
      constructor <;> intro h i <;> specialize h i <;> simpa only [dif_pos i.property] using h
    have hCraw : G' ⁻¹' (T.restrict ⁻¹' Set.univ.pi A) = fastActualCylinder μ G b H s T B := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,fastActualCylinder,
        Set.mem_iInter,G',fastEndpointActualMap,Finset.restrict_def,B]
      constructor <;> intro h i <;> specialize h i <;> simpa only [dif_pos i.property] using h
    rw [hEval _ hC,hCref,actual_fastCylinder_limit_readback μ G b H hs hN hP T hB,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [show n (T.restrict ⁻¹' Set.univ.pi A) = (μ.map G') (T.restrict ⁻¹' Set.univ.pi A) from rfl,
      Measure.map_apply hG hC,hCraw]
  let Pfin (T : Finset FastDiagonalIndex) : Measure (T → ℝ) :=
    Measure.pi fun k : T ↦ gaussianReal 0 ⟨fastDiagVariance H s k,(fastDiagVariance_pos H hs k).le⟩
  letI (T : Finset FastDiagonalIndex) : IsFiniteMeasure (Pfin T) := by
    dsimp [Pfin]
    infer_instance
  have hn : IsProjectiveLimit n Pfin := by
    intro T
    change (μ.map G').map T.restrict = _
    rw [Measure.map_map T.measurable_restrict hG]
    have hInd := (fastGaussianDiagonal_indep μ G b H hs).precomp
      (Subtype.coe_injective : Function.Injective (fun j : T ↦ (j : FastDiagonalIndex)))
    have hMeas (k : T) : Measurable (fastGaussianDiagonal μ G b H s k) :=
      measurable_isonormalSample μ G b _
    have h := (iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hMeas k).aemeasurable)).mp hInd
    have h1 (k : T) : μ.map (fastGaussianDiagonal μ G b H s k) =
        gaussianReal 0 ⟨fastDiagVariance H s k,(fastDiagVariance_pos H hs k).le⟩ :=
      fastGaussianDiagonal_exactVariance μ G b H hs k
    simp_rw [h1] at h
    exact h
  have hd : IsProjectiveLimit d Pfin := by
    intro T
    apply Eq.symm
    unfold Pfin
    refine Measure.pi_eq (fun A hA ↦ ?_)
    rw [Measure.map_apply T.measurable_restrict (MeasurableSet.univ_pi hA),hCyl T A hA,
      ← Measure.map_apply T.measurable_restrict (MeasurableSet.univ_pi hA), hn T]
    exact Measure.pi_pi _ _
  exact hn.unique hd

theorem fastEndpointBlock_mutual_ac (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    (fastEndpointActualLaw μ G b H s ≪ fastEndpointReferenceLaw μ G b H s) ∧
      (fastEndpointReferenceLaw μ G b H s ≪ fastEndpointActualLaw μ G b H s) := by
  obtain ⟨w, hw, _, hpos, he⟩ := fastEndpointBlock_positive_L2_density μ G b H hs hN
  rw [he]
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous'
    hw.ennreal_ofReal.aemeasurable ?_⟩
  filter_upwards [hpos] with ω hω
  exact (ENNReal.ofReal_pos.mpr hω).ne'

#print axioms fast_prefix_cylinder_readback
#print axioms fastEndpointBlock_positive_L2_density
#print axioms fastEndpointBlock_mutual_ac

end PositiveHurstFBM
