import FBMActualOriginalWeighted

/-!
The original shifted early history has no mass outside the actual
negative observed-state half-space and is nonzero whenever the true
early survival event has positive mass. The unchanged observation map
is a.e. the genuine evolving ordinary Lamperti process, not a new wall.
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

theorem affine_observation_reads_genuine_shift (H : PositiveHurst)
    (R : ContinuousOrdinaryFBM H ν) :
    ∃ O : LatentSampleSpace → ℝ, Measurable O ∧
      (∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) ∧
      ∀ y : State, O (packOrdinaryState (shift (delta H.h) y)) = O (packOrdinaryState y)-1 := by
  obtain ⟨O,hO,hAffine,hRead⟩ := uniform_coordinateAffine_readback μ G b
    (printedObservationCoeff H) (.inl true)
  refine ⟨O,hO,?_,?_⟩
  · intro t
    have he := hRead (stateFrame H t) (latentVector H t) (stateFrame_single H t)
    rw [printedObservation_in_actual_stateFrame H t] at he
    exact (ae_lampertiModified_isonormal μ ν G b H R t).trans he.symm
  · intro y
    rw [pack_shiftHhead,hAffine,printedObservationCoeff_at_Hhead]
    have hσ := (paper_sigma_pos H true).ne'
    rw [delta,one_div,mul_neg,mul_inv_cancel₀ hσ]
    exact (sub_eq_add_neg _ _).symm

theorem actualUnitInitialDensity_mass (H : PositiveHurst) :
    (∫⁻ y, actualUnitInitialDensity μ G b H y ∂stationaryEndpointLaw μ G b H) =
      μ (actualEarlyWall μ G b H) := by
  let Y := shift (delta H.h) ∘ latentStateSample μ G b H 0
  let E := actualEarlyWall μ G b H
  have hY : Measurable Y := (measurable_shift _).comp (measurable_latentStateSample μ G b H 0)
  rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,
    actualUnitInitialDensity_as_map μ G b H]
  change ((μ.restrict E).map Y) Set.univ = μ E
  rw [Measure.map_apply hY MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]

theorem actualUnitInitialDensity_supported (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    ∃ O : LatentSampleSpace → ℝ, Measurable O ∧
      (∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) ∧
      ∀ᵐ y ∂stationaryEndpointLaw μ G b H,
        actualUnitInitialDensity μ G b H y ≠ 0 → y ∈ genuineNegState O := by
  obtain ⟨O,hO,hObs,hShift⟩ := affine_observation_reads_genuine_shift μ ν G b H R
  refine ⟨O,hO,hObs,?_⟩
  let m := stationaryEndpointLaw μ G b H
  let w := actualUnitInitialDensity μ G b H
  let Y := shift (delta H.h) ∘ latentStateSample μ G b H 0
  let E := actualEarlyWall μ G b H
  let D := genuineNegState O
  have hD : MeasurableSet D := measurableSet_genuineNegState hO
  have hY : Measurable Y := (measurable_shift _).comp (measurable_latentStateSample μ G b H 0)
  have hLaw : m.withDensity w = (μ.restrict E).map Y := actualUnitInitialDensity_as_map μ G b H
  have hNe (ω : Ω) (h : unitWallShiftedObservation μ G b H 0 ω ≠ 0) :
      lampertiModified μ G b H 0 ω ≠ 1 := by
    intro he
    apply h
    simp [unitWallShiftedObservation,he]
  have hEv : ∀ᵐ ω ∂μ, ω ∈ E → Y ω ∈ D := by
    filter_upwards [hObs 0,ae_unitWallShiftedObservation_ne_zero μ ν G b H R 0] with ω hOω hNω
    intro hE
    have hEarly : lampertiModified μ G b H 0 ω ≤ 1 := by
      have h := hE (⟨0,by norm_num⟩ : EarlyWallClock)
      simpa using h
    change O (packOrdinaryState (shift (delta H.h) (latentStateSample μ G b H 0 ω))) < 0
    rw [hShift,pack_actualState]
    change lampertiModified μ G b H 0 ω = O (sampledLatentCoordinates μ G b H 0 ω) at hOω
    rw [← hOω,sub_lt_zero]
    exact lt_of_le_of_ne hEarly (hNe ω hNω)
  have hZero : (m.withDensity w) Dᶜ = 0 := by
    rw [hLaw,Measure.map_apply hY hD.compl,Measure.restrict_apply (hD.compl.preimage hY)]
    have hNull : μ {ω | ¬ (ω ∈ E → Y ω ∈ D)} = 0 := ae_iff.mp hEv
    exact measure_mono_null (by intro ω hω; exact fun hh ↦ hω.1 (hh hω.2)) hNull
  apply (ae_withDensity_iff (measurable_actualUnitInitialDensity μ G b H)).mp
  exact ae_iff.mpr hZero

theorem actualUnitInitialDensity_L2_ne_zero {H : PositiveHurst}
    (hEarly : 0 < μ (actualEarlyWall μ G b H)) :
    ((actualUnitInitialDensity_memLp μ G b H).toLp
      (fun y ↦ (actualUnitInitialDensity μ G b H y).toReal)) ≠ 0 := by
  intro hZero
  have h := (actualUnitInitialDensity_memLp μ G b H).coeFn_toLp
  rw [hZero] at h
  have hf := h.symm.trans (Lp.coeFn_zero ℝ 2 (stationaryEndpointLaw μ G b H))
  have hw : actualUnitInitialDensity μ G b H =ᵐ[stationaryEndpointLaw μ G b H]
      (0 : State → ℝ≥0∞) := by
    filter_upwards [hf] with y hy
    change (actualUnitInitialDensity μ G b H y).toReal = 0 at hy
    rw [← ENNReal.ofReal_toReal (actualUnitInitialDensity_finite μ G b H y),hy,ENNReal.ofReal_zero]
    rfl
  have hMass := actualUnitInitialDensity_mass μ G b H
  rw [lintegral_congr_ae hw] at hMass
  simp only [Pi.zero_apply,lintegral_zero] at hMass
  exact hEarly.ne' hMass.symm

#print axioms actualUnitInitialDensity_supported
#print axioms actualUnitInitialDensity_L2_ne_zero

end PositiveHurstFBM
