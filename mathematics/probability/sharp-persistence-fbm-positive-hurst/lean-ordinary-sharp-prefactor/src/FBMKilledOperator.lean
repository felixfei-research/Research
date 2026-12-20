import FBMKilledEndpointPositive
import FBMInvariantSplit
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
The actual continuous-time killed one-step operator, built on the invariant
probability law of the original ordinary fractional-Brownian lift. It is
not introduced as an assumed Gaussian kernel: take the two true endpoint
pullbacks into the probability space, mask by the actual continuous wall
event and the strict allowed endpoints, and take the adjoint pullback.
This is the contraction with the exact killed expectation pairing.
Not yet claimed here: semigroup composition, compactness, or spectrum.
-/

noncomputable section
set_option maxHeartbeats 900000
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

section Mask
variable {X : Type*} [MeasurableSpace X] (m : Measure X) {C : Set X} (hC : MeasurableSet C)

def wallMaskL2Fun (x : Lp ℝ 2 m) : Lp ℝ 2 m :=
  ((Lp.memLp x).indicator hC).toLp (C.indicator x)

theorem wallMaskL2Fun_ae (x : Lp ℝ 2 m) :
    (wallMaskL2Fun m hC x : X → ℝ) =ᵐ[m] C.indicator x :=
  ((Lp.memLp x).indicator hC).coeFn_toLp

private theorem wallMaskL2Fun_norm (x : Lp ℝ 2 m) : ‖wallMaskL2Fun m hC x‖ ≤ ‖x‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (wallMaskL2Fun_ae m hC x)]
  exact ENNReal.toReal_mono (Lp.memLp x).eLpNorm_ne_top (eLpNorm_indicator_le x)

private def wallMaskL2Linear : (Lp ℝ 2 m) →ₗ[ℝ] Lp ℝ 2 m where
  toFun := wallMaskL2Fun m hC
  map_add' x y := by
    apply Lp.ext
    filter_upwards [wallMaskL2Fun_ae m hC (x+y),wallMaskL2Fun_ae m hC x,
      wallMaskL2Fun_ae m hC y,Lp.coeFn_add (wallMaskL2Fun m hC x) (wallMaskL2Fun m hC y),
      Lp.coeFn_add x y] with a hxy hx hy ha hsum
    simp only [Pi.add_apply] at ha hsum
    rw [hxy,ha]
    by_cases h : a ∈ C
    · simpa only [Set.indicator_of_mem h,hx,hy] using hsum
    · simp only [Set.indicator_of_notMem h,hx,hy,add_zero]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [wallMaskL2Fun_ae m hC (c • x),wallMaskL2Fun_ae m hC x,
      Lp.coeFn_smul c (wallMaskL2Fun m hC x),Lp.coeFn_smul c x] with a hcx hx h1 h2
    simp only [RingHom.id_apply]
    simp only [Pi.smul_apply,smul_eq_mul] at h1 h2
    rw [hcx,h1]
    by_cases h : a ∈ C
    · simpa only [Set.indicator_of_mem h,hx] using h2
    · simp only [Set.indicator_of_notMem h,hx,mul_zero]

def wallMaskL2 : (Lp ℝ 2 m) →L[ℝ] Lp ℝ 2 m :=
  (wallMaskL2Linear m hC).mkContinuous 1 (fun x ↦ by
    change ‖wallMaskL2Fun m hC x‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact wallMaskL2Fun_norm m hC x)

theorem norm_wallMaskL2_le : ‖wallMaskL2 m hC‖ ≤ 1 := by
  unfold wallMaskL2
  exact LinearMap.mkContinuous_norm_le _ zero_le_one (fun x ↦ by
    change ‖wallMaskL2Fun m hC x‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact wallMaskL2Fun_norm m hC x)

end Mask

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def stationaryEndpointLaw (H : PositiveHurst) : Measure State :=
  μ.map (latentStateSample μ G b H 0)

theorem endpointSample_measurePreserving (H : PositiveHurst) (s : ℝ) :
    MeasurePreserving (latentStateSample μ G b H s) μ (stationaryEndpointLaw μ G b H) where
  measurable := measurable_latentStateSample μ G b H s
  map_eq := latentState_same_marginal μ G b H s 0

def killedOnPath (H : PositiveHurst) (s : ℝ) : Set Ω :=
  bridgeWindowBase μ G b H s ⁻¹' (bridgeWindowGood univ ∩ bridgeWindowWall s)

theorem measurableSet_killedOnPath (H : PositiveHurst) (s : ℝ) :
    MeasurableSet (killedOnPath μ G b H s) :=
  ((measurableSet_bridgeWindowGood MeasurableSet.univ).inter
    (measurableSet_bridgeWindowWall s)).preimage (measurable_bridgeWindowBase μ G b H s)

def endpointL2Pull (H : PositiveHurst) (s : ℝ) :
    Lp ℝ 2 (stationaryEndpointLaw μ G b H) →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (latentStateSample μ G b H s)
    (endpointSample_measurePreserving μ G b H s)

def actualKilledL2 (H : PositiveHurst) (s : ℝ) :
    (Lp ℝ 2 (stationaryEndpointLaw μ G b H)) →L[ℝ] Lp ℝ 2 (stationaryEndpointLaw μ G b H) :=
  ((endpointL2Pull μ G b H 0).toContinuousLinearMap.adjoint).comp
    ((wallMaskL2 μ (measurableSet_killedOnPath μ G b H s)).comp
      (endpointL2Pull μ G b H s).toContinuousLinearMap)

theorem actualKilledL2_contracts (H : PositiveHurst) (s : ℝ) :
    ‖actualKilledL2 μ G b H s‖ ≤ 1 := by
  have hn (t : ℝ) : ‖(endpointL2Pull μ G b H t).toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [LinearIsometry.coe_toContinuousLinearMap,LinearIsometry.norm_map,one_mul]
  have hm := norm_wallMaskL2_le μ (measurableSet_killedOnPath μ G b H s)
  have ha : ‖(endpointL2Pull μ G b H 0).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    change ‖ContinuousLinearMap.adjoint ((endpointL2Pull μ G b H 0).toContinuousLinearMap)‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact hn _
  unfold actualKilledL2
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  have hh : ‖(wallMaskL2 μ (measurableSet_killedOnPath μ G b H s)).comp
      (endpointL2Pull μ G b H s).toContinuousLinearMap‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      simpa using mul_le_mul hm (hn s) (norm_nonneg _) zero_le_one
  simpa using mul_le_mul ha hh (norm_nonneg _) zero_le_one

theorem actualKilledL2_expectation (H : PositiveHurst) (s : ℝ)
    (f g : Lp ℝ 2 (stationaryEndpointLaw μ G b H)) :
    ⟪f, actualKilledL2 μ G b H s g⟫_ℝ =
      ∫ ω in killedOnPath μ G b H s,
        f (latentStateSample μ G b H 0 ω) * g (latentStateSample μ G b H s ω) ∂μ := by
  let f₀ : Lp ℝ 2 μ := endpointL2Pull μ G b H 0 f
  let gₛ : Lp ℝ 2 μ := endpointL2Pull μ G b H s g
  let C := killedOnPath μ G b H s
  have hC := measurableSet_killedOnPath μ G b H s
  let gC : Lp ℝ 2 μ := wallMaskL2Fun μ hC gₛ
  rw [actualKilledL2,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪f₀,gC⟫_ℝ = _
  rw [L2.inner_def,← integral_indicator hC]
  apply integral_congr_ae
  have h₀ : (f₀ : Ω → ℝ) =ᵐ[μ] f ∘ latentStateSample μ G b H 0 :=
    Lp.coeFn_compMeasurePreserving _ _
  have hₛ : (gₛ : Ω → ℝ) =ᵐ[μ] g ∘ latentStateSample μ G b H s :=
    Lp.coeFn_compMeasurePreserving _ _
  filter_upwards [h₀,hₛ,wallMaskL2Fun_ae μ hC gₛ] with ω h0 h1 h2
  change f₀ ω = f (latentStateSample μ G b H 0 ω) at h0
  change gₛ ω = g (latentStateSample μ G b H s ω) at h1
  change ⟪f₀ ω,gC ω⟫_ℝ =
    C.indicator (fun ω ↦ f (latentStateSample μ G b H 0 ω) *
      g (latentStateSample μ G b H s ω)) ω
  rw [h0,h2]
  by_cases h : ω ∈ C
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,h1]
    simp [mul_comm]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,inner_zero_right]

theorem actualKilledL2_nonneg_pairing (H : PositiveHurst) (s : ℝ)
    (f g : Lp ℝ 2 (stationaryEndpointLaw μ G b H))
    (hf : ∀ᵐ x ∂stationaryEndpointLaw μ G b H, 0 ≤ f x)
    (hg : ∀ᵐ x ∂stationaryEndpointLaw μ G b H, 0 ≤ g x) :
    0 ≤ ⟪f, actualKilledL2 μ G b H s g⟫_ℝ := by
  rw [actualKilledL2_expectation]
  apply integral_nonneg_of_ae
  refine ae_restrict_of_ae ?_
  filter_upwards [(endpointSample_measurePreserving μ G b H 0).quasiMeasurePreserving.ae hf,
    (endpointSample_measurePreserving μ G b H s).quasiMeasurePreserving.ae hg] with ω h₀ hₛ
  exact mul_nonneg h₀ hₛ

def exactStatePairSample (H : PositiveHurst) (s : ℝ) (ω : Ω) : State × State :=
  (latentStateSample μ G b H 0 ω,latentStateSample μ G b H s ω)

theorem measurable_exactStatePairSample (H : PositiveHurst) (s : ℝ) :
    Measurable (exactStatePairSample μ G b H s) :=
  (measurable_latentStateSample μ G b H 0).prodMk (measurable_latentStateSample μ G b H s)

def exactKilledStatePair (H : PositiveHurst) (s : ℝ) : Measure (State × State) :=
  (μ.restrict (killedOnPath μ G b H s)).map (exactStatePairSample μ G b H s)

def unpackBridgeEndpointPair (y : BridgeEndpointIndex → ℝ) : State × State :=
  (unpackLatentState (fun k ↦ y (.inl (false,k))),
    unpackLatentState (fun k ↦ y (.inl (true,k))))

theorem measurable_unpackBridgeEndpointPair : Measurable unpackBridgeEndpointPair :=
  (measurable_unpackLatentState.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).prodMk
    (measurable_unpackLatentState.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))

theorem exactKilledStatePair_bridge (H : PositiveHurst) (s : ℝ) :
    exactKilledStatePair μ G b H s =
      (bridgeEndpointKilledMeasure μ G b H s).map unpackBridgeEndpointPair := by
  rw [exactKilledStatePair,bridgeEndpointKilledMeasure,
    Measure.map_map measurable_unpackBridgeEndpointPair
      (measurable_bridgeWindowEnds.comp (measurable_bridgeWindowBase μ G b H s))]
  rfl

theorem actualKilledL2_rectangle (H : PositiveHurst) (s : ℝ)
    {A B : Set State} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ⟪(indicatorConstLp 2 hA (by
      letI : IsProbabilityMeasure (stationaryEndpointLaw μ G b H) :=
        Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
      exact measure_ne_top _ A) (1 : ℝ) : Lp ℝ 2 (stationaryEndpointLaw μ G b H)),
      actualKilledL2 μ G b H s (indicatorConstLp 2 hB (by
      letI : IsProbabilityMeasure (stationaryEndpointLaw μ G b H) :=
        Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
      exact measure_ne_top _ B) (1 : ℝ))⟫_ℝ =
      (exactKilledStatePair μ G b H s (A ×ˢ B)).toReal := by
  let M := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure M :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  let a : Lp ℝ 2 M := indicatorConstLp 2 hA (measure_ne_top M A) 1
  let c : Lp ℝ 2 M := indicatorConstLp 2 hB (measure_ne_top M B) 1
  let C := killedOnPath μ G b H s
  let P := exactStatePairSample μ G b H s
  have hmP : Measurable P := measurable_exactStatePairSample μ G b H s
  have ha : (a : State → ℝ) =ᵐ[M] A.indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  have hc : (c : State → ℝ) =ᵐ[M] B.indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  have ha' := (endpointSample_measurePreserving μ G b H 0).quasiMeasurePreserving.ae_eq_comp ha
  have hc' := (endpointSample_measurePreserving μ G b H s).quasiMeasurePreserving.ae_eq_comp hc
  change ⟪a,actualKilledL2 μ G b H s c⟫_ℝ = _
  rw [actualKilledL2_expectation,exactKilledStatePair,Measure.map_apply hmP (hA.prod hB)]
  change (∫ ω in C, a (latentStateSample μ G b H 0 ω) * c (latentStateSample μ G b H s ω) ∂μ) =
     (μ.restrict C).real (P ⁻¹' (A ×ˢ B))
  rw [← integral_indicator_one (μ := μ.restrict C) ((hA.prod hB).preimage hmP)]
  apply integral_congr_ae
  have ha'' : ∀ᵐ ω ∂μ.restrict C, a (latentStateSample μ G b H 0 ω) =
      A.indicator (fun _ ↦ 1) (latentStateSample μ G b H 0 ω) := ae_restrict_of_ae ha'
  have hc'' : ∀ᵐ ω ∂μ.restrict C, c (latentStateSample μ G b H s ω) =
      B.indicator (fun _ ↦ 1) (latentStateSample μ G b H s ω) := ae_restrict_of_ae hc'
  filter_upwards [ha'',hc''] with ω h1 h2
  rw [h1,h2]
  by_cases h0 : latentStateSample μ G b H 0 ω ∈ A <;>
    by_cases hS : latentStateSample μ G b H s ω ∈ B <;>
    simp [P,exactStatePairSample,h0,hS]

variable {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsFiniteMeasure ν]

theorem ae_killedOnPath_actual (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν)
    {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂μ, ω ∈ killedOnPath μ G b H s ↔
      (lampertiModified μ G b H 0 ω < 0 ∧ lampertiModified μ G b H s ω < 0) ∧
        ∀ t ∈ Icc (0 : ℝ) s, lampertiModified μ G b H t ω ≤ 0 := by
  filter_upwards [ae_bridgeWindowWall_base_iff_actual μ ν G b H R hs] with ω hω
  change (bridgeWindowBase μ G b H s ω ∈ bridgeWindowGood univ ∧
    bridgeWindowBase μ G b H s ω ∈ bridgeWindowWall s) ↔ _
  rw [hω]
  simp [bridgeWindowGood,bridgeWindowBase,bridgeEndpointClock]

#print axioms actualKilledL2_contracts
#print axioms actualKilledL2_expectation
#print axioms actualKilledL2_rectangle
#print axioms actualKilledL2_nonneg_pairing
#print axioms ae_killedOnPath_actual

end PositiveHurstFBM
