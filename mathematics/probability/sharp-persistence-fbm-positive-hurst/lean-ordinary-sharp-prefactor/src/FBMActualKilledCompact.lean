import FBMKilledDensity
import FBMActualKilledDensityAtTime
import FBMKernelCompact
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
The exact killed Gaussian-lift operator agrees with the L²-kernel
operator determined by the genuine killed endpoint law. Once the
complete actual Gaussian endpoint law supplies its L² density,
compactness applies to the original paper's operator, not to a
replacement finite-state process.
-/

noncomputable section
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem actualKilledL2_eq_endpoint_kernel (H : PositiveHurst) (s : ℝ)
    {k : State × State → ℝ} (hk : Measurable k) (hk₀ : ∀ z, 0 ≤ k z)
    (hk2 : MemLp k 2 ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)))
    (hLaw : exactKilledStatePair μ G b H s =
      ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)).withDensity
        (fun z ↦ ENNReal.ofReal (k z))) :
    letI : IsProbabilityMeasure (stationaryEndpointLaw μ G b H) :=
      Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
    actualKilledL2 μ G b H s =
      realKernelOp (stationaryEndpointLaw μ G b H) (stationaryEndpointLaw μ G b H) (hk2.toLp k) := by
  let m := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure m :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  let K := actualKilledL2 μ G b H s
  let z := hk2.toLp k
  let V := realKernelOp m m z
  have hRect {A B : Set State} (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ⟪stateIndicatorL2 hA,K (stateIndicatorL2 hB)⟫_ℝ =
        ⟪stateIndicatorL2 hA,V (stateIndicatorL2 hB)⟫_ℝ := by
    have h := actualKilledL2_rectangle μ G b H s hA hB
    change ⟪stateIndicatorL2 hA,K (stateIndicatorL2 hB)⟫_ℝ =
      (exactKilledStatePair μ G b H s (A ×ˢ B)).toReal at h
    rw [h]
    change (exactKilledStatePair μ G b H s (A ×ˢ B)).toReal =
      ⟪endpointTestIndicator m hA,realKernelOp m m z (endpointTestIndicator m hB)⟫_ℝ
    rw [realKernelOp_pair,realL2_tensor_endpointIndicators,rectangleKernel_inner,
      hLaw,withDensity_apply _ (hA.prod hB)]
    have he : (∫ y in A ×ˢ B, z y ∂m.prod m) = ∫ y in A ×ˢ B, k y ∂m.prod m :=
      integral_congr_ae (ae_restrict_of_ae hk2.coeFn_toLp)
    rw [he]
    have hi : Integrable k ((m.prod m).restrict (A ×ˢ B)) :=
      (hk2.integrable (by norm_num)).restrict
    have hn : 0 ≤ᵐ[(m.prod m).restrict (A ×ˢ B)] k := ae_of_all _ hk₀
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]
  have hInd {B : Set State} (hB : MeasurableSet B) :
      K (stateIndicatorL2 hB) = V (stateIndicatorL2 hB) := by
    apply Lp.ext
    refine Lp.ae_eq_of_forall_setIntegral_eq _ _ (by norm_num) (by norm_num)
      (fun _ _ _ ↦ ((Lp.memLp _).integrable (by norm_num)).integrableOn)
      (fun _ _ _ ↦ ((Lp.memLp _).integrable (by norm_num)).integrableOn) ?_
    intro A hA _
    rw [← stateIndicatorL2_inner hA (K (stateIndicatorL2 hB)),
      ← stateIndicatorL2_inner hA (V (stateIndicatorL2 hB))]
    exact hRect hA hB
  apply ContinuousLinearMap.ext
  intro g
  refine Lp.induction (p := 2) (μ := m) (by norm_num) (fun g ↦ K g = V g) (fun c B hB hμB ↦ ?_)
    (fun f g hf hg _ h₁ h₂ ↦ by simp only [map_add,h₁,h₂])
    (isClosed_eq K.continuous V.continuous) g
  rw [Lp.simpleFunc.coe_indicatorConst]
  have he : (indicatorConstLp 2 hB hμB.ne c : Lp ℝ 2 m) = c • stateIndicatorL2 hB := by
    apply Lp.ext
    have h₀ : ((indicatorConstLp 2 hB hμB.ne c : Lp ℝ 2 m) : State → ℝ) =ᵐ[m] B.indicator (fun _ ↦ c) :=
      indicatorConstLp_coeFn
    have h₁ : ((stateIndicatorL2 hB : Lp ℝ 2 m) : State → ℝ) =ᵐ[m] B.indicator (fun _ ↦ 1) :=
      indicatorConstLp_coeFn
    filter_upwards [h₀,h₁,Lp.coeFn_smul c (stateIndicatorL2 hB : Lp ℝ 2 m)] with y h₀ h₁ h₂
    simp only [Pi.smul_apply,smul_eq_mul] at h₂
    rw [h₀,h₂,h₁]
    by_cases h : y ∈ B <;> simp [h]
  change K (indicatorConstLp 2 hB hμB.ne c) = V (indicatorConstLp 2 hB hμB.ne c)
  rw [he,map_smul,map_smul,hInd hB]

theorem actualKilledL2_compact_of_fullGaussian_density
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {s : ℝ} (hs : 0 < s)
    {w : State × State → ℝ} (hw : Measurable w)
    (hMem : MemLp w 2 ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)))
    (hPos : ∀ᵐ z ∂(stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H), 0 < w z)
    (hFull : exactUnkilledEndpointPair μ G b H s =
      ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)).withDensity
        (fun z ↦ ENNReal.ofReal (w z))) :
    IsCompactOperator (actualKilledL2 μ G b H s) := by
  obtain ⟨O,hO,hObs⟩ := actual_Lamperti_is_fixed_Borel_state_observation μ G b ν H R
  obtain ⟨k,hk,hk2,hk₀,_,hLaw⟩ :=
    actualKilledStatePair_positive_L2_of_fullGaussian_density μ ν G b H R hs hO hObs hw hMem hPos hFull
  letI : IsProbabilityMeasure (stationaryEndpointLaw μ G b H) :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  rw [actualKilledL2_eq_endpoint_kernel μ G b H s hk hk₀ hk2 hLaw]
  exact realKernelOp_compact _ _ _

theorem actualKilledL2_eventually_compact (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    ∀ᶠ s : ℝ in atTop, 0 < s ∧ IsCompactOperator (actualKilledL2 μ G b H s) := by
  let m := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure m :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  filter_upwards [eventually_actualKilledStatePair_positive_L2 μ ν G b H R]
    with s hs
  obtain ⟨hs₀,O,k,_,_,hk,hk2,hk₀,_,hKLaw⟩ := hs
  refine ⟨hs₀,?_⟩
  rw [actualKilledL2_eq_endpoint_kernel μ G b H s hk hk₀ hk2 hKLaw]
  exact realKernelOp_compact m m _

theorem actualKilledL2_compact_at_some_positive_time (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    ∃ s : ℝ, 0 < s ∧ IsCompactOperator (actualKilledL2 μ G b H s) :=
  (actualKilledL2_eventually_compact μ ν G b H R).exists

#print axioms actualKilledL2_eventually_compact
#print axioms actualKilledL2_eq_endpoint_kernel
#print axioms actualKilledL2_compact_of_fullGaussian_density

end PositiveHurstFBM
