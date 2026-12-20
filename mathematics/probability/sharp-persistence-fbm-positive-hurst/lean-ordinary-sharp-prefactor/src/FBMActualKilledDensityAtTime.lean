import FBMActualFullEndpointDensity
import FBMKilledDensity
import FBMEndpointDecay

/-!
The actual continuous-window killed endpoint law has a nonnegative L²
density on the invariant product, a.e. strictly positive on the true
negative-state domain squared, at every adequately separated pair of
clocks. The full unkilled Gaussian density is derived, not assumed.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem actualKilledStatePair_positive_L2_at_large_elapsed
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    let m := stationaryEndpointLaw μ G b H
    ∃ (O : LatentSampleSpace → ℝ) (k : State × State → ℝ),
      Measurable O ∧
      (∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) ∧
      Measurable k ∧ MemLp k 2 (m.prod m) ∧ (∀ z, 0 ≤ k z) ∧
      (∀ᵐ z ∂(m.prod m).restrict (genuineNegState O ×ˢ genuineNegState O), 0 < k z) ∧
      exactKilledStatePair μ G b H s = (m.prod m).withDensity (fun z ↦ ENNReal.ofReal (k z)) := by
  obtain ⟨w,hw,hw2,_,hwPos,hwLaw⟩ := exactUnkilledEndpointPair_positive_L2_density μ G b H hs hN
  obtain ⟨O,hO,hObs⟩ := actual_Lamperti_is_fixed_Borel_state_observation μ G b ν H R
  obtain ⟨k,hk,hk2,hk₀,hkP,hkLaw⟩ :=
    actualKilledStatePair_positive_L2_of_fullGaussian_density μ ν G b H R hs hO hObs hw hw2 hwPos hwLaw
  exact ⟨O,k,hO,hObs,hk,hk2,hk₀,hkP,hkLaw⟩

theorem eventually_actualKilledStatePair_positive_L2
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    let m := stationaryEndpointLaw μ G b H
    ∀ᶠ s : ℝ in atTop, 0 < s ∧
      ∃ (O : LatentSampleSpace → ℝ) (k : State × State → ℝ),
        Measurable O ∧
        (∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) ∧
        Measurable k ∧ MemLp k 2 (m.prod m) ∧ (∀ z, 0 ≤ k z) ∧
        (∀ᵐ z ∂(m.prod m).restrict (genuineNegState O ×ˢ genuineNegState O), 0 < k z) ∧
        exactKilledStatePair μ G b H s = (m.prod m).withDensity (fun z ↦ ENNReal.ofReal (k z)) := by
  have hBound : ∀ᶠ s : ℝ in atTop, ‖endpointCross H s‖ < 1/8 :=
    (endpointCross_tendsto_zero H).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [eventually_gt_atTop (0 : ℝ),hBound] with s hs hN
  exact ⟨hs,actualKilledStatePair_positive_L2_at_large_elapsed μ ν G b H R hs hN⟩

#print axioms actualKilledStatePair_positive_L2_at_large_elapsed
#print axioms eventually_actualKilledStatePair_positive_L2

end PositiveHurstFBM
