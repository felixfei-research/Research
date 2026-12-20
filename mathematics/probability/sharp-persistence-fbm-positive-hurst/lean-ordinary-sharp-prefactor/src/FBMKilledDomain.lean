import FBMKilledSemigroup

/-!
The actual killed operator at elapsed time zero is the orthogonal
cutoff to the genuinely observed negative state half-space. This
identifies the full stationary L² implementation with the supported
space appearing in the persistence proof. Once the semigroup is
checked, the nonzero spectral problem therefore lies on that supported
space, not on an artificial full-state extension.
-/

noncomputable section
set_option maxHeartbeats 850000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def genuineNegState (O : LatentSampleSpace → ℝ) : Set State :=
  {y | O (packOrdinaryState y) < 0}

theorem measurableSet_genuineNegState {O : LatentSampleSpace → ℝ}
    (hO : Measurable O) : MeasurableSet (genuineNegState O) :=
  measurableSet_lt (hO.comp measurable_packOrdinaryState) measurable_const

theorem genuineNegative_state_at_fixed_clock (H : PositiveHurst) {O : LatentSampleSpace → ℝ}
    (hO : ∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) (t : ℝ) :
    (latentStateSample μ G b H t ⁻¹' genuineNegState O : Set Ω) =ᵐ[μ]
      ({ω | lampertiModified μ G b H t ω < 0} : Set Ω) := by
  filter_upwards [hO t] with ω he
  apply propext
  change O (packOrdinaryState (latentStateSample μ G b H t ω)) < 0 ↔
    lampertiModified μ G b H t ω < 0
  rw [pack_actualState,he] <;> rfl

theorem actualKilledL2_zero_is_negative_cutoff (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    ∃ O : LatentSampleSpace → ℝ, ∃ hO : Measurable O,
      (∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) ∧
      actualKilledL2 μ G b H 0 =
        wallMaskL2 (stationaryEndpointLaw μ G b H) (measurableSet_genuineNegState hO) := by
  obtain ⟨O,hO,hObs⟩ := actual_Lamperti_is_fixed_Borel_state_observation μ G b ν H R
  refine ⟨O,hO,hObs,?_⟩
  let m := stationaryEndpointLaw μ G b H
  let D := genuineNegState O
  have hD : MeasurableSet D := measurableSet_genuineNegState hO
  let Y := latentStateSample μ G b H 0
  have hY : Measurable Y := measurable_latentStateSample μ G b H 0
  have hK0 : (killedOnPath μ G b H 0 : Set Ω) =ᵐ[μ] (Y ⁻¹' D : Set Ω) := by
    have hClock : (killedOnPath μ G b H 0 : Set Ω) =ᵐ[μ]
        ({ω | lampertiModified μ G b H 0 ω < 0} : Set Ω) := by
      filter_upwards [ae_killedOnPath_actual μ G b ν H R (le_refl (0 : ℝ))] with ω he
      apply propext
      change ω ∈ killedOnPath μ G b H 0 ↔ lampertiModified μ G b H 0 ω < 0
      refine he.trans ?_
      constructor
      · exact fun h ↦ h.1.1
      · intro h
        refine ⟨⟨h,h⟩,?_⟩
        intro u hu
        have hu0 : u = 0 := le_antisymm hu.2 hu.1
        simpa only [hu0] using h.le
    exact hClock.trans (genuineNegative_state_at_fixed_clock μ G b H hObs 0).symm
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℝ
  intro f
  have hMg : (wallMaskL2 m hD g : State → ℝ) =ᵐ[m] D.indicator g :=
    wallMaskL2Fun_ae m hD g
  have hRight :
      ⟪f,wallMaskL2 m hD g⟫_ℝ = ∫ y in D,f y*g y ∂m := by
    rw [L2.inner_def,← integral_indicator hD]
    apply integral_congr_ae
    filter_upwards [hMg] with y hy
    rw [hy]
    by_cases h : y ∈ D <;> simp [h,mul_comm]
  rw [hRight,actualKilledL2_expectation,Measure.restrict_congr_set hK0]
  have hL : AEStronglyMeasurable (fun y ↦ f y*g y) ((μ.restrict (Y ⁻¹' D)).map Y) := by
    rw [← Measure.restrict_map hY hD]
    exact ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)).restrict
  change (∫ ω in Y ⁻¹' D, f (Y ω)*g (Y ω) ∂μ) = ∫ y in D,f y*g y ∂μ.map Y
  rw [Measure.restrict_map hY hD]
  exact (integral_map hY.aemeasurable hL).symm

theorem actualKilledL2_continuous_clock_on_negative_cutoff
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    ∃ O : LatentSampleSpace → ℝ, ∃ hO : Measurable O,
      (∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) ∧
      actualKilledL2 μ G b H 0 =
        wallMaskL2 (stationaryEndpointLaw μ G b H) (measurableSet_genuineNegState hO) ∧
      ∀ s : ℝ, 0 ≤ s →
        let M := wallMaskL2 (stationaryEndpointLaw μ G b H) (measurableSet_genuineNegState hO)
        actualKilledL2 μ G b H s = M.comp ((actualKilledL2 μ G b H s).comp M) := by
  obtain ⟨O,hO,hObs,hZero⟩ := actualKilledL2_zero_is_negative_cutoff μ ν G b H R
  refine ⟨O,hO,hObs,hZero,fun s hs ↦ ?_⟩
  have hLeft := actualKilledL2_semigroup μ ν G b H R (s := 0) (t := s) le_rfl hs
  have hRight := actualKilledL2_semigroup μ ν G b H R (s := s) (t := 0) hs le_rfl
  simp only [zero_add,hZero] at hLeft
  simp only [add_zero,hZero] at hRight
  change actualKilledL2 μ G b H s =
    (wallMaskL2 (stationaryEndpointLaw μ G b H) (measurableSet_genuineNegState hO)).comp
      ((actualKilledL2 μ G b H s).comp
        (wallMaskL2 (stationaryEndpointLaw μ G b H) (measurableSet_genuineNegState hO)))
  exact hLeft.trans (congrArg
    (fun A ↦ (wallMaskL2 (stationaryEndpointLaw μ G b H) (measurableSet_genuineNegState hO)).comp A)
    hRight)

#print axioms actualKilledL2_zero_is_negative_cutoff
#print axioms actualKilledL2_continuous_clock_on_negative_cutoff

end PositiveHurstFBM
