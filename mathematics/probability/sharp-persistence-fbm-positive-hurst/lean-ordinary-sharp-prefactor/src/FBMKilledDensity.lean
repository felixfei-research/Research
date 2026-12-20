import FBMKilledDomain
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
For the literal stationary fBM state pair, pass an L² density of the
complete unkilled Gaussian law (both slow and all fast coordinates)
to the strict-interior killed kernel. Here the required complete
Gaussian density remains an explicit input, not an assumed fact or
a conclusion from the fast-list-only L² theorem.
-/

noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def exactUnkilledEndpointPair (H : PositiveHurst) (s : ℝ) : Measure (State × State) :=
  μ.map (exactStatePairSample μ G b H s)

theorem exactKilledStatePair_le_unkilled (H : PositiveHurst) (s : ℝ) :
    exactKilledStatePair μ G b H s ≤ exactUnkilledEndpointPair μ G b H s :=
  Measure.map_mono Measure.restrict_le_self (measurable_exactStatePairSample μ G b H s)

theorem exactAllowedEndpointPair_is_unkilled_restrict (H : PositiveHurst) (s : ℝ)
    {O : LatentSampleSpace → ℝ} (hO : Measurable O)
    (hObs : ∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) :
    (bridgeEndpointAllowedMeasure μ G b H s).map unpackBridgeEndpointPair =
      (exactUnkilledEndpointPair μ G b H s).restrict (genuineNegState O ×ˢ genuineNegState O) := by
  let D := genuineNegState O
  let E := D ×ˢ D
  let Z := exactStatePairSample μ G b H s
  have hD : MeasurableSet D := measurableSet_genuineNegState hO
  have hE : MeasurableSet E := hD.prod hD
  have hZ : Measurable Z := measurable_exactStatePairSample μ G b H s
  let C := bridgeWindowBase μ G b H s ⁻¹' bridgeWindowGood univ
  have hC : (C : Set Ω) =ᵐ[μ] (Z ⁻¹' E : Set Ω) := by
    filter_upwards [genuineNegative_state_at_fixed_clock μ G b H hObs 0,
      genuineNegative_state_at_fixed_clock μ G b H hObs s] with ω h0 hs
    apply propext
    have h0' : latentStateSample μ G b H 0 ω ∈ D ↔ lampertiModified μ G b H 0 ω < 0 :=
      Iff.of_eq h0
    have hs' : latentStateSample μ G b H s ω ∈ D ↔ lampertiModified μ G b H s ω < 0 :=
      Iff.of_eq hs
    change (_ ∈ (univ : Set (BridgeEndpointIndex → ℝ)) ∧
        lampertiModified μ G b H 0 ω < 0 ∧ lampertiModified μ G b H s ω < 0) ↔
      (latentStateSample μ G b H 0 ω ∈ D ∧ latentStateSample μ G b H s ω ∈ D)
    simp only [Set.mem_univ,true_and,h0',hs']
  rw [bridgeEndpointAllowedMeasure,Measure.map_map measurable_unpackBridgeEndpointPair
    (measurable_bridgeWindowEnds.comp (measurable_bridgeWindowBase μ G b H s))]
  change (μ.restrict C).map Z = (μ.map Z).restrict E
  rw [Measure.restrict_congr_set hC,Measure.restrict_map hZ hE]

theorem actualAllowedStatePair_ac_killed (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν)
    {s : ℝ} (hs : 0 < s) {O : LatentSampleSpace → ℝ} (hO : Measurable O)
    (hObs : ∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) :
    (exactUnkilledEndpointPair μ G b H s).restrict (genuineNegState O ×ˢ genuineNegState O) ≪
      exactKilledStatePair μ G b H s := by
  rw [← exactAllowedEndpointPair_is_unkilled_restrict μ G b H s hO hObs,
    exactKilledStatePair_bridge μ G b H s]
  apply Measure.AbsolutelyContinuous.mk
  intro C hC hz
  rw [Measure.map_apply measurable_unpackBridgeEndpointPair hC] at hz ⊢
  exact (bridge_killed_endpoint_mutual_ac μ ν G b H R hs).2 hz

theorem actualKilledStatePair_positive_L2_of_fullGaussian_density
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {s : ℝ} (hs : 0 < s)
    {O : LatentSampleSpace → ℝ} (hO : Measurable O)
    (hObs : ∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t)
    {w : State × State → ℝ} (hw : Measurable w)
    (hMem : MemLp w 2 ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)))
    (hPos : ∀ᵐ z ∂(stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H), 0 < w z)
    (hFull : exactUnkilledEndpointPair μ G b H s =
      ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)).withDensity
        (fun z ↦ ENNReal.ofReal (w z))) :
    ∃ k : State × State → ℝ, Measurable k ∧
      MemLp k 2 ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)) ∧
      (∀ z, 0 ≤ k z) ∧
      (∀ᵐ z ∂((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)).restrict
        (genuineNegState O ×ˢ genuineNegState O), 0 < k z) ∧
      exactKilledStatePair μ G b H s =
        ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)).withDensity
          (fun z ↦ ENNReal.ofReal (k z)) := by
  let m := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure m :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  let n := m.prod m
  letI : IsFiniteMeasure n := by dsimp [n]; infer_instance
  let U := exactUnkilledEndpointPair μ G b H s
  let K := exactKilledStatePair μ G b H s
  letI : IsFiniteMeasure K := by unfold K exactKilledStatePair; infer_instance
  letI : K.HaveLebesgueDecomposition n := Measure.haveLebesgueDecomposition_of_finiteMeasure
  let D := genuineNegState O
  let E := D ×ˢ D
  have hD : MeasurableSet D := measurableSet_genuineNegState hO
  have hE : MeasurableSet E := hD.prod hD
  have hKU : K ≤ U := exactKilledStatePair_le_unkilled μ G b H s
  have hU : U = n.withDensity (fun z ↦ ENNReal.ofReal (w z)) := hFull
  have hKn : K ≪ n := (Measure.absolutelyContinuous_of_le hKU).trans
    (by rw [hU]; exact withDensity_absolutelyContinuous _ _)
  let k (z : State × State) := (K.rnDeriv n z).toReal
  have hm : Measurable k := (Measure.measurable_rnDeriv K n).ennreal_toReal
  have hdom : (K.rnDeriv n) ≤ᵐ[n] (fun z ↦ ENNReal.ofReal (w z)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv K n)
    intro A hA _
    rw [← withDensity_apply _ hA,← withDensity_apply _ hA,
      Measure.withDensity_rnDeriv_eq _ _ hKn,← hU]
    exact hKU A
  have hkMem : MemLp k 2 n := hMem.mono' hm.aestronglyMeasurable (by
    filter_upwards [hdom,hPos] with z hz hp
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hz).trans_eq (ENNReal.toReal_ofReal hp.le))
  have hRestr : n.restrict E ≪ U.restrict E := by
    rw [hU,restrict_withDensity hE]
    apply withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable
    filter_upwards [ae_restrict_of_ae (s := E) hPos] with z hz
    exact (ENNReal.ofReal_pos.mpr hz).ne'
  have hRev : n.restrict E ≪ K := hRestr.trans (actualAllowedStatePair_ac_killed μ ν G b H R hs hO hObs)
  refine ⟨k,hm,hkMem,fun _ ↦ ENNReal.toReal_nonneg,?_,?_⟩
  · filter_upwards [hRev.ae_le (Measure.rnDeriv_pos hKn),
      ae_restrict_of_ae (s := E) (Measure.rnDeriv_lt_top K n)]
      with z hZ hFin
    exact ENNReal.toReal_pos hZ.ne' hFin.ne
  · apply (Measure.withDensity_rnDeriv_eq K n hKn).symm.trans
    apply withDensity_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top K n] with z hz
    exact (ENNReal.ofReal_toReal hz.ne).symm

#print axioms actualAllowedStatePair_ac_killed
#print axioms actualKilledStatePair_positive_L2_of_fullGaussian_density

end PositiveHurstFBM
