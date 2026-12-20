import FBMActualKilledCompact
import FBMKernelSections
import FBMPositiveKernelMinorization
import FBML2ConeGrowth

/-!
Ordinary positive-Hurst fBM §5: positive growth rate of the genuine
killed endpoint operator. The one-time negative half-space has positive
stationary mass, and the actual strictly positive killed kernel is
minorized on a positive-mass row set. No uniform all-endpoint lower
bound or self-adjointness is assumed.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

section Kernel
variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]

theorem realKernelOp_positivePowerGrowth_on_negative_domain
    {D : Set X} (hD : MeasurableSet D) (hMass : 0 < m D)
    {k : X × X → ℝ} (hk : Measurable k) (hk2 : MemLp k 2 (m.prod m))
    (hk₀ : ∀ z, 0 ≤ k z)
    (hkPos : ∀ᵐ z ∂(m.prod m).restrict (D ×ˢ D), 0 < k z) :
    0 < positivePowerGrowth (realKernelOp m m (hk2.toLp k)) := by
  let n := m.restrict D
  letI : NeZero n := ⟨fun hn ↦ hMass.ne' (by
    have h := congrArg (fun μ : Measure X ↦ μ univ) hn
    simpa [n,Measure.restrict_apply MeasurableSet.univ] using h)⟩
  have hKPos : ∀ᵐ z ∂n.prod n, 0 < k z := by simpa [n,Measure.prod_restrict] using hkPos
  have hKInt : Integrable k (n.prod n) := by
    rw [show n.prod n = (m.prod m).restrict (D ×ˢ D) by
      exact Measure.prod_restrict D D]
    exact (hk2.integrable (by norm_num)).restrict
  obtain ⟨U,c,hU,hUm,hc,hK⟩ := positiveKernel_section_minorization n hk hk₀ hKInt hKPos
  let A := U ∩ D
  have hA : MeasurableSet A := hU.inter hD
  have hAm : 0 < m.real A := by
    simpa only [n,Measure.real,Measure.restrict_apply hU,A] using hUm
  have hSect : ∀ᵐ x ∂m, A.indicator (fun _ ↦ c) x ≤ ∫ y in A, k (x,y) ∂m := by
    have hRestr := (ae_restrict_iff' hD).mp hK
    filter_upwards [hRestr] with x hx
    by_cases hDx : x ∈ D
    · have hEq : A.indicator (fun _ ↦ c) x = U.indicator (fun _ ↦ c) x := by
        by_cases hUx : x ∈ U <;> simp [A,hUx,hDx]
      rw [hEq]
      simpa only [n,Measure.restrict_restrict hU,A] using hx hDx
    · rw [Set.indicator_of_notMem (show x ∉ A from fun hxA ↦ hDx hxA.2)]
      exact integral_nonneg fun y ↦ hk₀ (x,y)
  let K := realKernelOp m m (hk2.toLp k)
  let f := endpointTestIndicator m hA
  have hfAE : (f : X → ℝ) =ᵐ[m] A.indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  have hf₀ : 0 ≤ f := by
    apply (Lp.coeFn_nonneg f).mp
    filter_upwards [hfAE] with x hx
    by_cases h : x ∈ A <;> simp [hx,h]
  have hf : f ≠ 0 := by
    apply norm_pos_iff.mp
    change 0 < ‖indicatorConstLp 2 hA (measure_ne_top m A) (1 : ℝ)‖
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hAm _)
  have hPos : ConePreserving (realL2PositiveCone m) K := by
    intro g hg
    apply (mem_realL2PositiveCone m _).2
    exact (Lp.coeFn_nonneg _).mp (realKernelOp_nonnegative m hk2 hk₀ g
      ((Lp.coeFn_nonneg g).mpr ((mem_realL2PositiveCone m _).1 hg)))
  have hSub : c • f ≤ K f := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul c f,hfAE,ae_realKernelOp_sections m hk2 f,hSect]
      with x hC hF hKF hx
    rw [hC,hKF]
    simp only [Pi.smul_apply,smul_eq_mul,hF]
    have hR : (∫ y, k (x,y)*f y ∂m) = ∫ y in A, k (x,y) ∂m := by
      rw [← integral_indicator hA]
      apply integral_congr_ae
      filter_upwards [hfAE] with y hy
      by_cases hAy : y ∈ A <;> simp [hy,hAy]
    rw [hR]
    by_cases hAx : x ∈ A
    · simpa [hAx] using hx
    · simpa [hAx] using hx
  exact hc.trans_le (realL2_positivePowerGrowth_of_subfixed m hPos hc hf hf₀ hSub)

end Kernel

section Actual
variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem genuineNegState_positive_stationary (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν)
    {O : LatentSampleSpace → ℝ} (hO : Measurable O)
    (hObs : ∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) :
    0 < stationaryEndpointLaw μ G b H (genuineNegState O) := by
  have hLaw := lampertiModified_standard_normal μ G b ν H R 0
  have hD : MeasurableSet (genuineNegState O) := measurableSet_genuineNegState hO
  have hEq : stationaryEndpointLaw μ G b H (genuineNegState O) = gaussianReal 0 1 (Iio 0) := by
    rw [stationaryEndpointLaw,Measure.map_apply (measurable_latentStateSample μ G b H 0) hD,
      measure_congr (genuineNegative_state_at_fixed_clock μ G b H hObs 0),← hLaw,
      Measure.map_apply (measurable_lampertiModified μ G b H 0) measurableSet_Iio]
    rfl
  rw [hEq]
  apply pos_iff_ne_zero.mpr
  intro hz
  have hAC : (volume : Measure ℝ) ≪ gaussianReal 0 1 := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    apply withDensity_absolutelyContinuous' (measurable_gaussianPDF _ _).aemeasurable
    exact ae_of_all _ fun _ ↦ (gaussianPDF_pos _ one_ne_zero _).ne'
  have hNull := hAC hz
  rw [Real.volume_Iio] at hNull
  exact ENNReal.top_ne_zero hNull

theorem actualKilled_positive_growth_at_large_clock (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν)
    {s : ℝ} (hs : 0 < s)
    {w : State × State → ℝ} (hw : Measurable w)
    (hMem : MemLp w 2 ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)))
    (hPos : ∀ᵐ z ∂(stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H), 0 < w z)
    (hFull : exactUnkilledEndpointPair μ G b H s =
      ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)).withDensity
        (fun z ↦ ENNReal.ofReal (w z))) :
    0 < positivePowerGrowth (actualKilledL2 μ G b H s) := by
  obtain ⟨O,hO,hObs⟩ := actual_Lamperti_is_fixed_Borel_state_observation μ G b ν H R
  obtain ⟨k,hk,hK2,hk₀,hkPos,hKLaw⟩ :=
    actualKilledStatePair_positive_L2_of_fullGaussian_density μ ν G b H R hs hO hObs hw hMem hPos hFull
  let m := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure m :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  rw [actualKilledL2_eq_endpoint_kernel μ G b H s hk hk₀ hK2 hKLaw]
  exact realKernelOp_positivePowerGrowth_on_negative_domain m (measurableSet_genuineNegState hO)
    (genuineNegState_positive_stationary μ ν G b H R hO hObs) hk hK2 hk₀ hkPos

end Actual

#print axioms genuineNegState_positive_stationary
#print axioms actualKilled_positive_growth_at_large_clock

end PositiveHurstFBM
