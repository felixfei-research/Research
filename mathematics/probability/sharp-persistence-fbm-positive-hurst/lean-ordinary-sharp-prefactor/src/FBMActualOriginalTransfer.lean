import FBMAffineKilledKernel
import FBMOriginalWallClock
import FBMTransfer
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
Exact original early history is retained. The actual original-unit
survival is obtained by changing just the initial H-head in the genuine
killed conditional kernel, not by replacing the initial history with
stationarity. The same conditional kernel is the already-verified
L² operator on the required terminal indicator.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem trueKilledWitness_ae_unique {J : Type*}
    (H : PositiveHurst) (s : ℝ) (B : Set State) {p q : LatentSampleSpace → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q)
    (hP : TrueKilledConditionalWitness (J := J) μ G b H s B p)
    (hQ : TrueKilledConditionalWitness (J := J) μ G b H s B q) :
    p ∘ packOrdinaryState =ᵐ[stationaryEndpointLaw μ G b H] q ∘ packOrdinaryState := by
  let m := stationaryEndpointLaw μ G b H
  let Y := latentStateSample μ G b H 0
  have hy : Measurable Y := measurable_latentStateSample μ G b H 0
  letI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map hy.aemeasurable
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hp.comp measurable_packOrdinaryState)
    (hq.comp measurable_packOrdinaryState)
  intro A hA _
  let r : J → ℝ := fun _ ↦ 0
  let X : Set (MarkovPastIndex J → ℝ) :=
    (fun a ↦ unpackLatentState (fun i ↦ a (.inl (),i))) ⁻¹' A
  have hX : MeasurableSet X := hA.preimage
    (measurable_unpackLatentState.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  have he : trueMarkovPast μ G b H 0 r ⁻¹' X = Y ⁻¹' A := rfl
  have hC := (hP 0 r (fun _ ↦ le_rfl) X hX).symm.trans (hQ 0 r (fun _ ↦ le_rfl) X hX)
  rw [he] at hC
  have hLift (a : LatentSampleSpace → ℝ≥0∞) (ha : Measurable a) :
      (∫⁻ y in A, (a ∘ packOrdinaryState) y ∂m) =
        ∫⁻ ω in Y ⁻¹' A, a (sampledLatentCoordinates μ G b H 0 ω) ∂μ := by
    change (∫⁻ y in A, (a ∘ packOrdinaryState) y ∂μ.map Y) = _
    rw [Measure.restrict_map hy hA,lintegral_map (ha.comp measurable_packOrdinaryState) hy]
    apply lintegral_congr
    intro ω
    exact congrArg a (pack_actualState μ G b H 0 ω)
  rw [hLift p hp,hLift q hq]
  exact hC

theorem ae_original_future_shifted_wall (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν)
    {s : ℝ} (hs : 0 ≤ s) :
    ((unitShiftFutureSkeleton H (trueWallClockTime s) ∘
        trueMarkovFuture μ G b H 0 (trueWallClockTime s)) ⁻¹' wallFutureTest (Set.univ : Set State) : Set Ω)
      =ᵐ[μ] (actualLateUnitShiftedWall μ G b H s : Set Ω) := by
  filter_upwards [ae_trueMarkovFuture_continuous_observations μ G b ν H R 0 (trueWallClockTime s)]
    with ω hω
  apply propext
  let V := trueMarkovFuture μ G b H 0 (trueWallClockTime s) ω
  let D := unitShiftFutureSkeleton H (trueWallClockTime s) V
  have hDiff (e : TrueWallClock s) :
      D (e,none) = unitWallShiftedObservation μ G b H (trueWallClockTime s e) ω := by
    change V (e,none) + (endpointCross H (trueWallClockTime s e)
      (genuineFutureCoeff H none)) (.inl true)*(-delta H.h) = _
    have he : V (e,none) = lampertiModified μ G b H (0+trueWallClockTime s e) ω := hω e
    rw [he,zero_add,genuine_markov_mean_unit_shift H (trueWallClockTime_nonneg hs e)]
    exact (sub_eq_add_neg _ _).symm
  change (D (.inl false,none) < 0 ∧ D (.inl true,none) < 0 ∧
      (∀ q : WallLocalRat s, D (.inr q,none) ≤ 0) ∧ wallTerminalState D ∈ (Set.univ : Set State)) ↔ _
  simp only [actualLateUnitShiftedWall,Set.mem_univ,and_true,hDiff,
    trueWallClockTime,Bool.false_eq_true,if_false,if_true] <;> rfl

theorem actual_original_unitWall_conditioned
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {s : ℝ} (hs : 0 ≤ s) :
    letI : IsProbabilityMeasure (stationaryEndpointLaw μ G b H) :=
      Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
    ∃ p : LatentSampleSpace → ℝ≥0∞, Measurable p ∧ (∀ y, p y ≤ 1) ∧
      (actualKilledL2 μ G b H s
        (stateIndicatorL2 (MeasurableSet.univ : MeasurableSet (Set.univ : Set State))) : State → ℝ)
        =ᵐ[stationaryEndpointLaw μ G b H] (fun y ↦ (p (packOrdinaryState y)).toReal) ∧
      μ (actualOriginalUnitWall μ G b H s) =
        ∫⁻ ω in actualEarlyWall μ G b H,
          p (packOrdinaryState (shift (delta H.h) (latentStateSample μ G b H 0 ω))) ∂μ := by
  let m := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure m :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  let B : Set State := Set.univ
  have hB : MeasurableSet B := MeasurableSet.univ
  obtain ⟨p,hp,hBound,hAffine⟩ :=
    actual_affine_killed_probability (J := EarlyWallClock) μ G b H hs hB
  have hPW : TrueKilledConditionalWitness (J := EarlyWallClock) μ G b H s B p := by
    intro t r hr A hA
    have h := hAffine t r hr A hA 0
    have hE : ((trueMarkovPast μ G b H t r ⁻¹' A) ∩
        ((futureHheadTranslate H (trueWallClockTime s) 0 ∘
          trueMarkovFuture μ G b H t (trueWallClockTime s)) ⁻¹' wallFutureTest B) : Set Ω) =ᵐ[μ]
        ((trueMarkovPast μ G b H t r ⁻¹' A) ∩
          (shiftedActualAlive μ G b H t s ∩ latentStateSample μ G b H (t+s) ⁻¹' B) : Set Ω) := by
      filter_upwards [ae_wallFutureTest_actual μ ν G b H R t s B] with ω hω
      apply propext
      change
        (trueMarkovPast μ G b H t r ω ∈ A ∧
          futureHheadTranslate H (trueWallClockTime s) 0
            (trueMarkovFuture μ G b H t (trueWallClockTime s) ω) ∈ wallFutureTest B) ↔
        (trueMarkovPast μ G b H t r ω ∈ A ∧ ω ∈ shiftedActualAlive μ G b H t s ∧
          latentStateSample μ G b H (t+s) ω ∈ B)
      rw [futureHheadTranslate_zero]
      exact and_congr_right (fun _ ↦ hω)
    rw [measure_congr hE] at h
    simpa only [addLatentCoordinate_zero] using h
  obtain ⟨p₀,hp₀,_,hW₀,hLK⟩ :=
    actualKilledL2_terminal_indicator_readback (J := EarlyWallClock) μ ν G b H R hs hB
  have hPae := trueKilledWitness_ae_unique μ G b H s B hp hp₀ hPW hW₀
  have hOp : (actualKilledL2 μ G b H s (stateIndicatorL2 hB) : State → ℝ) =ᵐ[m]
      (fun y ↦ (p (packOrdinaryState y)).toReal) :=
    hLK.trans (hPae.symm.fun_comp ENNReal.toReal)
  refine ⟨p,hp,hBound,hOp,?_⟩
  obtain ⟨O,hO,hObs⟩ := actual_Lamperti_is_fixed_Borel_state_observation μ G b ν H R
  let r (q : EarlyWallClock) := (q.1 : ℝ)
  let A := earlyStateWall H O
  let S := trueMarkovPast μ G b H 0 r ⁻¹' A
  let Future := (unitShiftFutureSkeleton H (trueWallClockTime s) ∘
       trueMarkovFuture μ G b H 0 (trueWallClockTime s)) ⁻¹' wallFutureTest B
  have hA : MeasurableSet A := measurableSet_earlyStateWall H hO
  have hEA : (actualEarlyWall μ G b H : Set Ω) =ᵐ[μ] (S : Set Ω) :=
    ae_actualEarlyWall_state_test μ G b H hObs
  have hLate : (Future : Set Ω) =ᵐ[μ] (actualLateUnitShiftedWall μ G b H s : Set Ω) :=
    ae_original_future_shifted_wall μ ν G b H R hs
  have hMatch : (actualOriginalUnitWall μ G b H s : Set Ω) =ᵐ[μ] (S ∩ Future : Set Ω) := by
    refine (ae_actual_original_unitWall_splits μ ν G b H R hs).trans ?_
    filter_upwards [hEA,hLate] with ω h1 h2
    apply propext
    change (ω ∈ actualEarlyWall μ G b H ∧ ω ∈ actualLateUnitShiftedWall μ G b H s) ↔
      (ω ∈ S ∧ ω ∈ Future)
    exact and_congr (Iff.of_eq h1) (Iff.of_eq h2).symm
  have hP := hAffine 0 r (fun q ↦ q.property) A hA (-delta H.h)
  change μ (S ∩ Future) = ∫⁻ ω in S,
    p (addLatentCoordinate (.inl true) (-delta H.h) (sampledLatentCoordinates μ G b H 0 ω)) ∂μ at hP
  rw [measure_congr hMatch,hP,Measure.restrict_congr_set hEA.symm]
  apply lintegral_congr
  intro ω
  rw [pack_shiftHhead,pack_actualState]

#print axioms trueKilledWitness_ae_unique
#print axioms actual_original_unitWall_conditioned

end PositiveHurstFBM
