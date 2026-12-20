import FBMActualKilledRealClock
import FBMActualInitialSupport
import FBMMolchanExponent
import FBMOriginalPathTransport
import FBMCanonicalWhiteSeed

/-!
Exact original-time ordinary-fBM sharp prefactor. Molchan's established
logarithmic exponent for the very same fixed unit-wall probability is
a named analytic input. It supplies no spectral mode, early-history
weight, rate of convergence, or sharp constant.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def actualOrdinaryUnitSurvival (H : PositiveHurst) (t : ℝ) : ℝ :=
  (μ (actualOriginalUnitWall μ G b H (Real.log t))).toReal

private theorem genuineNegState_aeeq_of_observation (H : PositiveHurst)
    {O O' : LatentSampleSpace → ℝ} (hO : Measurable O) (hO' : Measurable O')
    (hRead : ∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t)
    (hRead' : ∀ t, lampertiModified μ G b H t =ᵐ[μ] O' ∘ sampledLatentCoordinates μ G b H t) :
    genuineNegState O =ᵐ[stationaryEndpointLaw μ G b H] genuineNegState O' := by
  let D := genuineNegState O
  let D' := genuineNegState O'
  have hD : MeasurableSet D := measurableSet_genuineNegState hO
  have hD' : MeasurableSet D' := measurableSet_genuineNegState hO'
  have hSet : MeasurableSet {y | (y ∈ D) = (y ∈ D')} := by
    have he : {y | (y ∈ D) = (y ∈ D')} = (D ∩ D') ∪ (Dᶜ ∩ D'ᶜ) := by
      ext x
      by_cases h : x ∈ D <;> by_cases h' : x ∈ D' <;> simp [h,h']
    rw [he]
    exact (hD.inter hD').union (hD.compl.inter hD'.compl)
  change ∀ᵐ y ∂μ.map (latentStateSample μ G b H 0), (y ∈ D) = (y ∈ D')
  apply (ae_map_iff (measurable_latentStateSample μ G b H 0).aemeasurable hSet).2
  exact (genuineNegative_state_at_fixed_clock μ G b H hRead 0).trans
    (genuineNegative_state_at_fixed_clock μ G b H hRead' 0).symm

private theorem positive_early_record_from_molchan (H : PositiveHurst)
    (R : ContinuousOrdinaryFBM H ν)
    (molchan : Tendsto (fun t : ℝ ↦ Real.log (actualOrdinaryUnitSurvival μ G b H t)/Real.log t)
      atTop (𝓝 (-(1-H.h)))) :
    0 < μ (actualEarlyWall μ G b H) := by
  have hNeg : -(1-H.h) < 0 := neg_lt_zero.mpr (sub_pos.mpr H.hone)
  have hEv := molchan.eventually (gt_mem_nhds hNeg)
  obtain ⟨t,ht,hNt⟩ := ((eventually_ge_atTop (1 : ℝ)).and hEv).exists
  have hp : 0 < actualOrdinaryUnitSurvival μ G b H t := by
    apply lt_of_le_of_ne ENNReal.toReal_nonneg
    intro e
    change 0 = actualOrdinaryUnitSurvival μ G b H t at e
    rw [← e,Real.log_zero,zero_div] at hNt
    exact lt_irrefl _ hNt
  have hs : 0 ≤ Real.log t := Real.log_nonneg ht
  have hSubset :
      μ (actualOriginalUnitWall μ G b H (Real.log t)) ≤ μ (actualEarlyWall μ G b H) := by
    rw [measure_congr (ae_actual_original_unitWall_splits μ ν G b H R hs)]
    exact measure_mono Set.inter_subset_left
  exact (ENNReal.toReal_pos_iff.mp hp).1.trans_le hSubset

set_option maxHeartbeats 900000 in
theorem actualOrdinaryUnitSurvival_sharp_of_molchan (H : PositiveHurst)
    (R : ContinuousOrdinaryFBM H ν)
    (molchan : Tendsto (fun t : ℝ ↦ Real.log (actualOrdinaryUnitSurvival μ G b H t)/Real.log t)
      atTop (𝓝 (-(1-H.h)))) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun t : ℝ ↦ actualOrdinaryUnitSurvival μ G b H t * t^(1-H.h))
        atTop (𝓝 C) := by
  let m := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure m :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  obtain ⟨O,θ,ψ,v,hO,hObs,_,hψ,hv,hψP,hvP,_,_,_,_,hQ⟩ :=
    actualKilled_realTime_rank_one μ ν G b H R
  let D := genuineNegState O
  have hD : MeasurableSet D := measurableSet_genuineNegState hO
  have hDmass : 0 < m D := genuineNegState_positive_stationary μ ν G b H R hO hObs
  let K := actualKilledL2 μ G b H
  let φ := innerSL ℝ v
  let P := positiveModeProjection φ ψ
  change Tendsto (fun z : ℝ ↦ Real.exp (θ*z) • K z) atTop (𝓝 P) at hQ
  obtain ⟨g,hg,hgPair⟩ := actual_original_unitWall_weighted_killed_pair μ ν G b H R
  have hEarly := positive_early_record_from_molchan μ ν G b H R molchan
  have hG₀ : 0 ≤ g := by
    apply (Lp.coeFn_nonneg g).mp
    filter_upwards [hg] with y hy
    rw [hy]
    exact ENNReal.toReal_nonneg
  have hgNe : g ≠ 0 := by
    let gf := (actualUnitInitialDensity_memLp μ G b H).toLp
      (fun y ↦ (actualUnitInitialDensity μ G b H y).toReal)
    have he : g = gf := Lp.ext (hg.trans (actualUnitInitialDensity_memLp μ G b H).coeFn_toLp.symm)
    rw [he]
    exact actualUnitInitialDensity_L2_ne_zero μ G b hEarly
  obtain ⟨O',hO',hObs',hgSupp⟩ := actualUnitInitialDensity_supported μ ν G b H R
  have hSame := genuineNegState_aeeq_of_observation μ G b H hO hO' hObs hObs'
  have hgCut : ∀ᵐ y ∂m, y ∉ D → g y = 0 := by
    filter_upwards [hg,hSame,hgSupp] with y hy hDsym hW hyD
    rw [hy]
    have hz : actualUnitInitialDensity μ G b H y = 0 := by
      by_contra hn
      exact hyD ((Iff.of_eq hDsym).mpr (hW hn))
    rw [hz,ENNReal.toReal_zero]
  let one : Lp ℝ 2 m := stateIndicatorL2 (MeasurableSet.univ : MeasurableSet (univ : Set State))
  have hOneAE : (one : State → ℝ) =ᵐ[m] (fun _ ↦ 1) := by
    simpa only [Set.indicator_univ] using
      (indicatorConstLp_coeFn : (one : State → ℝ) =ᵐ[m] (univ : Set State).indicator (fun _ ↦ 1))
  have hOne₀ : 0 ≤ one := by
    apply (Lp.coeFn_nonneg one).mp
    filter_upwards [hOneAE] with y hy
    rw [hy]
    exact zero_le_one
  have hOneMass : 0 < m.restrict D (Function.support (one : State → ℝ)) := by
    have h : Function.support (one : State → ℝ) =ᵐ[m.restrict D] (univ : Set State) :=
      eventuallyEq_univ.mpr (by
        filter_upwards [ae_restrict_of_ae (s := D) hOneAE] with y hy
        change one y ≠ 0
        simpa only [hy] using (one_ne_zero : (1 : ℝ) ≠ 0))
    rw [measure_congr h,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact hDmass
  let C := φ one * ⟪g,ψ⟫_ℝ
  have hOneP : 0 < φ one := realL2_positive_inner_on_domain m hD hv hOne₀ hvP hOneMass
  have hgPos : 0 < ⟪g,ψ⟫_ℝ := by
    rw [real_inner_comm]
    exact realL2_positive_inner_on_domain m hD hψ hG₀ hψP
      (realL2_support_mass_on_domain m hD g hgNe hgCut)
  have hC : 0 < C := mul_pos hOneP hgPos
  let evalOne : (Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) →L[ℝ] Lp ℝ 2 m :=
    ContinuousLinearMap.apply ℝ (Lp ℝ 2 m) one
  let J := (innerSL ℝ g).comp evalOne
  have hJP : J P = C := by
    change ⟪g,φ one • ψ⟫_ℝ = C
    rw [real_inner_smul_right]
  have hLim := J.continuous.continuousAt.tendsto.comp (hQ.comp Real.tendsto_log_atTop)
  rw [hJP] at hLim
  have hEq : (fun t : ℝ ↦ actualOrdinaryUnitSurvival μ G b H t*t^θ) =ᶠ[atTop]
      (fun t : ℝ ↦ J (Real.exp (θ*Real.log t) • K (Real.log t))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht₀ := zero_lt_one.trans_le ht
    have hL := hgPair (Real.log t) (Real.log_nonneg ht)
    change actualOrdinaryUnitSurvival μ G b H t*t^θ =
      ⟪g,Real.exp (θ*Real.log t) • K (Real.log t) one⟫_ℝ
    change actualOrdinaryUnitSurvival μ G b H t = ⟪g,K (Real.log t) one⟫_ℝ at hL
    rw [hL,real_inner_smul_right,Real.rpow_def_of_pos ht₀,mul_comm (Real.log t),mul_comm]
  have hScale : Tendsto (fun t : ℝ ↦ actualOrdinaryUnitSurvival μ G b H t*t^θ) atTop (𝓝 C) :=
    (tendsto_congr' hEq).mpr hLim
  have hθ : θ = 1-H.h := originalSharp_exponent_identification hC hScale molchan
  exact ⟨C,hC,by simpa only [hθ] using hScale⟩

set_option maxHeartbeats 600000 in
include μ G b in
theorem referenceOrdinaryUnitSurvival_sharp_of_molchan (H : PositiveHurst)
    (R : ContinuousOrdinaryFBM H ν)
    (molchan : Tendsto (fun t : ℝ ↦ Real.log (referenceOrdinaryUnitSurvival ν R t)/Real.log t)
      atTop (𝓝 (-(1-H.h)))) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun t : ℝ ↦ referenceOrdinaryUnitSurvival ν R t * t^(1-H.h))
        atTop (𝓝 C) := by
  have hEq : actualOrdinaryUnitSurvival μ G b H =ᶠ[atTop] referenceOrdinaryUnitSurvival ν R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact congrArg ENNReal.toReal (actual_originalUnitWall_eq_reference_measure μ ν G b H R ht)
  have hMol : Tendsto (fun t : ℝ ↦ Real.log (actualOrdinaryUnitSurvival μ G b H t)/Real.log t)
      atTop (𝓝 (-(1-H.h))) := by
    apply (tendsto_congr' _).mpr molchan
    filter_upwards [hEq] with t ht
    rw [ht]
  obtain ⟨C,hC,hLim⟩ := actualOrdinaryUnitSurvival_sharp_of_molchan μ ν G b H R hMol
  refine ⟨C,hC,(tendsto_congr' ?_).mp hLim⟩
  filter_upwards [hEq] with t ht
  rw [ht]

theorem continuousOrdinaryFBM_unitWall_sharp_of_molchan (H : PositiveHurst)
    (R : ContinuousOrdinaryFBM H ν)
    (molchan : Tendsto (fun t : ℝ ↦ Real.log (referenceOrdinaryUnitSurvival ν R t)/Real.log t)
      atTop (𝓝 (-(1-H.h)))) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun t : ℝ ↦ referenceOrdinaryUnitSurvival ν R t * t^(1-H.h))
        atTop (𝓝 C) := by
  exact referenceOrdinaryUnitSurvival_sharp_of_molchan canonicalWhiteMeasure ν
    canonicalWhiteSeed canonicalWhiteBasis H R molchan

#check continuousOrdinaryFBM_unitWall_sharp_of_molchan

#print axioms actualOrdinaryUnitSurvival_sharp_of_molchan
#print axioms referenceOrdinaryUnitSurvival_sharp_of_molchan
#print axioms continuousOrdinaryFBM_unitWall_sharp_of_molchan

end PositiveHurstFBM
