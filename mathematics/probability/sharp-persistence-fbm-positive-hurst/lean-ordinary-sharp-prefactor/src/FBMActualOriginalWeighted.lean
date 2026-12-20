import FBMActualOriginalTransfer
import FBMKilledDomain

/-!
Original early-history weighted measure and its exact pairing with
the true continuous-time killed L² semigroup. This uses the genuine
one-coordinate Gaussian shift, not an unweighted stationary restart.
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

def actualEarlyStateMeasure (H : PositiveHurst) : Measure State :=
  (μ.restrict (actualEarlyWall μ G b H)).map (latentStateSample μ G b H 0)

def actualUnitInitialDensity (H : PositiveHurst) : State → ℝ≥0∞ :=
  shiftedWeight (delta H.h) (earlyWeight (actualEarlyStateMeasure μ G b H)
    (stationaryEndpointLaw μ G b H))

theorem measurable_actualUnitInitialDensity (H : PositiveHurst) :
    Measurable (actualUnitInitialDensity μ G b H) :=
  measurable_shiftedWeight _ (measurable_earlyWeight _ _)

theorem actualUnitInitialDensity_finite (H : PositiveHurst) (y : State) :
    actualUnitInitialDensity μ G b H y ≠ ∞ :=
  shiftedWeight_ne_top _ (earlyWeight_le_one _ _) y

theorem actualUnitInitialDensity_as_map (H : PositiveHurst) :
    (stationaryEndpointLaw μ G b H).withDensity (actualUnitInitialDensity μ G b H) =
      (μ.restrict (actualEarlyWall μ G b H)).map
        (shift (delta H.h) ∘ latentStateSample μ G b H 0) := by
  let m := stationaryEndpointLaw μ G b H
  let N := actualEarlyStateMeasure μ G b H
  let ρ := μ.map (latentStateRest μ G b H 0)
  letI : IsProbabilityMeasure ρ :=
    Measure.isProbabilityMeasure_map (measurable_latentStateRest μ G b H 0).aemeasurable
  have hm : m = stationary ρ := latentState_product_head μ G b H 0
  letI : IsFiniteMeasure m := by unfold m stationaryEndpointLaw; infer_instance
  letI : IsFiniteMeasure N := by unfold N actualEarlyStateMeasure; infer_instance
  have hN : N ≤ m :=
    Measure.map_mono Measure.restrict_le_self (measurable_latentStateSample μ G b H 0)
  have hEq : (stationary ρ).withDensity (earlyWeight N (stationary ρ)) = N :=
    withDensity_earlyWeight (hm ▸ hN)
  let d := delta H.h
  change m.withDensity (shiftedWeight d (earlyWeight N m)) =
    (μ.restrict (actualEarlyWall μ G b H)).map (shift d ∘ latentStateSample μ G b H 0)
  rw [hm,← shifted_weighted_measure d ρ (measurable_earlyWeight N (stationary ρ)),
    hEq]
  exact Measure.map_map (measurable_shift d) (measurable_latentStateSample μ G b H 0)

theorem actualUnitInitialDensity_memLp (H : PositiveHurst) :
    MemLp (fun y ↦ (actualUnitInitialDensity μ G b H y).toReal) 2 (stationaryEndpointLaw μ G b H) := by
  let ρ := μ.map (latentStateRest μ G b H 0)
  letI : IsProbabilityMeasure ρ :=
    Measure.isProbabilityMeasure_map (measurable_latentStateRest μ G b H 0).aemeasurable
  have hm : stationaryEndpointLaw μ G b H = stationary ρ := latentState_product_head μ G b H 0
  unfold actualUnitInitialDensity
  rw [hm]
  exact shiftedWeight_memLp _ ρ (measurable_earlyWeight _ _) (earlyWeight_le_one _ _)

theorem actual_original_unitWall_weighted_killed_pair
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    letI : IsProbabilityMeasure (stationaryEndpointLaw μ G b H) :=
      Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
    ∃ g : Lp ℝ 2 (stationaryEndpointLaw μ G b H),
      (g : State → ℝ) =ᵐ[stationaryEndpointLaw μ G b H]
        (fun y ↦ (actualUnitInitialDensity μ G b H y).toReal) ∧
      ∀ s : ℝ, 0 ≤ s →
        (μ (actualOriginalUnitWall μ G b H s)).toReal =
          ⟪g,actualKilledL2 μ G b H s
            (stateIndicatorL2 (MeasurableSet.univ : MeasurableSet (Set.univ : Set State)))⟫_ℝ := by
  let m := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure m :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  let w := actualUnitInitialDensity μ G b H
  let f (y : State) := (w y).toReal
  have hW : Measurable w := measurable_actualUnitInitialDensity μ G b H
  have hf : MemLp f 2 m := actualUnitInitialDensity_memLp μ G b H
  let g := hf.toLp f
  have hg : (g : State → ℝ) =ᵐ[m] f := hf.coeFn_toLp
  refine ⟨g,hg,?_⟩
  intro s hs
  let d := delta H.h
  let Y := shift d ∘ latentStateSample μ G b H 0
  let E := actualEarlyWall μ G b H
  let K := actualKilledL2 μ G b H s
    (stateIndicatorL2 (MeasurableSet.univ : MeasurableSet (Set.univ : Set State)))
  obtain ⟨p,hp,hp₁,hK,hOrig⟩ := actual_original_unitWall_conditioned μ ν G b H R hs
  have hPack : Measurable (p ∘ packOrdinaryState) := hp.comp measurable_packOrdinaryState
  let P (y : State) := p (packOrdinaryState y)
  have hPM : Measurable P := hPack
  let u (y : State) := (P y).toReal
  have hmY : Measurable Y := (measurable_shift d).comp (measurable_latentStateSample μ G b H 0)
  have hHist : m.withDensity w = (μ.restrict E).map Y := actualUnitInitialDensity_as_map μ G b H
  have hL :
      μ (actualOriginalUnitWall μ G b H s) = ∫⁻ y, w y*P y ∂m := by
    change μ (actualOriginalUnitWall μ G b H s) = ∫⁻ y, w y*P y ∂m
    rw [hOrig]
    calc
      _ = ∫⁻ y, P y ∂(μ.restrict E).map Y := (lintegral_map hPack hmY).symm
      _ = _ := by
        rw [← hHist]
        exact lintegral_withDensity_eq_lintegral_mul m hW hPM
  have hu : MemLp u 2 m := (memLp_congr_ae (show (K : State → ℝ) =ᵐ[m] u from hK)).1 (Lp.memLp K)
  have hi : Integrable (f*u) m := hf.integrable_mul hu
  have hNN : 0 ≤ᵐ[m] f*u := ae_of_all _ (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have he : (∫⁻ y, w y*P y ∂m) = ∫⁻ y, ENNReal.ofReal (f y*u y) ∂m := by
    apply lintegral_congr
    intro y
    rw [← ENNReal.toReal_mul,ENNReal.ofReal_toReal
      (ENNReal.mul_ne_top (actualUnitInitialDensity_finite μ G b H y)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hp₁ _)))]
  have hPair : ⟪g,K⟫_ℝ = ∫ y, f y*u y ∂m := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg,hK] with y h₁ h₂
    change g y = f y at h₁
    change K y = u y at h₂
    rw [h₁,h₂]
    simp [mul_comm]
  have hi' : Integrable (fun y : State ↦ f y*u y) m := hi
  have hNN' : ∀ᵐ y ∂m, 0 ≤ f y*u y := hNN
  have hENN : ENNReal.ofReal (∫ y, f y*u y ∂m) =
      ∫⁻ y, ENNReal.ofReal (f y*u y) ∂m := ofReal_integral_eq_lintegral_ofReal hi' hNN'
  change (μ (actualOriginalUnitWall μ G b H s)).toReal = ⟪g,K⟫_ℝ
  rw [hL,he,← hENN,ENNReal.toReal_ofReal (integral_nonneg_of_ae hNN'),hPair]

#print axioms actualUnitInitialDensity_as_map
#print axioms actual_original_unitWall_weighted_killed_pair

end PositiveHurstFBM
