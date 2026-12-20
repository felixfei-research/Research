import FBMEndpointCubeDensity
import FBMEndpointReferenceLaw

/-!
The full ordinary-fBM endpoint density on the literal product of
stationary state laws. This is the exact endpoint law needed as
input by subsequent killed-operator compactness, not a replacement
reference or an abstract density assumption.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def rawEndpointFlatEquiv : State × State ≃ᵐ EndpointCubeFlatSpace :=
  rawEndpointCubeEquiv.trans flattenEndpointCubeEquiv

variable {Ω I : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem referenceEndpointFlatLaw_exact_raw (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) :
    (referenceEndpointCubeFlatLaw μ G b H s).map rawEndpointFlatEquiv.symm =
      (stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H) := by
  let m := fastEndpointReferenceLaw μ G b H s
  letI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map
    (measurable_fastEndpointReferenceMap μ G b H s).aemeasurable
  let g := independentSlowNormals
  letI : IsProbabilityMeasure g := by unfold g independentSlowNormals; infer_instance
  have he : (rawEndpointFlatEquiv.symm : EndpointCubeFlatSpace → State × State) =
      cubeToRawEndpoint ∘ (MeasurableEquiv.prodAssoc : EndpointCubeFlatSpace ≃ᵐ GaussianEndpointCube) := rfl
  change ((m.prod g).prod g).map rawEndpointFlatEquiv.symm = _
  rw [he,← Measure.map_map measurable_cubeToRawEndpoint MeasurableEquiv.prodAssoc.measurable,
    Measure.prodAssoc_prod]
  exact referenceEndpointCubeRaw_law μ G b H hs hN

theorem exactUnkilledEndpointPair_positive_L2_density (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ w : State × State → ℝ, Measurable w ∧
      MemLp w 2 ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)) ∧
      (∀ z, 0 ≤ w z) ∧
      (∀ᵐ z ∂(stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H), 0 < w z) ∧
      μ.map (exactStatePairSample μ G b H s) =
        ((stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)).withDensity
          (fun z ↦ ENNReal.ofReal (w z)) := by
  obtain ⟨w,hw,hw2,hw₀,hwPos,hwLaw⟩ := actualEndpointCubeFlatLaw_positive_L2_density μ G b H hs hN
  let e := rawEndpointFlatEquiv
  let m := (stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H)
  let r := referenceEndpointCubeFlatLaw μ G b H s
  let k := μ.map (exactStatePairSample μ G b H s)
  have hRef : m.map e = r :=
    (MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq e).mpr (referenceEndpointFlatLaw_exact_raw μ G b H hs hN).symm
  have hAct : k.map e = actualEndpointCubeFlatLaw μ G b H s :=
    (actualEndpointCubeFlatLaw_as_raw_map μ G b H s).symm
  let q : State × State → ℝ := w ∘ e
  have hq : Measurable q := hw.comp e.measurable
  have hM : MeasurePreserving e m r := ⟨e.measurable,hRef⟩
  have hq2 : MemLp q 2 m := hw2.comp_measurePreserving hM
  have hqPos : ∀ᵐ z ∂m, 0 < q z := hM.quasiMeasurePreserving.ae hwPos
  refine ⟨q,hq,hq2,fun z ↦ hw₀ (e z),hqPos,?_⟩
  change k = m.withDensity (fun z ↦ ENNReal.ofReal (q z))
  apply MeasurableEquiv.map_measurableEquiv_injective e
  change k.map e = (m.withDensity ((fun z ↦ ENNReal.ofReal (w z)) ∘ e)).map e
  rw [hAct,hwLaw,map_input_withDensity m e.measurable hw.ennreal_ofReal,hRef]

#print axioms exactUnkilledEndpointPair_positive_L2_density

end PositiveHurstFBM
