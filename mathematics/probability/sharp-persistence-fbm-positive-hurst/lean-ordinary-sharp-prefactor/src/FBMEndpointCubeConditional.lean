import FBMEndpointCubeBase

/-!
Change the actual joint regression law back to the raw endpoint
coordinate cube: both diagonal fast lists and the old heads first,
then the two new slow heads. The conditional law is still the exact
two affine independent Gaussian innovations; this is not an
assumption of a Gaussian density in the raw coordinate space.
-/

noncomputable section
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

abbrev EndpointCubeBaseSpace := FastCoordinateSpace × (Bool → ℝ)
abbrev EndpointCubeFlatSpace := EndpointCubeBaseSpace × (Bool → ℝ)

def flattenEndpointCube (z : GaussianEndpointCube) : EndpointCubeFlatSpace :=
  ((z.1,z.2.1),z.2.2)

def unflattenEndpointCube (z : EndpointCubeFlatSpace) : GaussianEndpointCube :=
  (z.1.1,(z.1.2,z.2))

def flattenEndpointCubeEquiv : GaussianEndpointCube ≃ᵐ EndpointCubeFlatSpace where
  toFun := flattenEndpointCube
  invFun := unflattenEndpointCube
  left_inv z := rfl
  right_inv z := rfl
  measurable_toFun := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  measurable_invFun := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def actualEndpointCubeBaseLaw (H : PositiveHurst) (s : ℝ) : Measure EndpointCubeBaseSpace :=
  (fastEndpointActualLaw μ G b H s).prod independentSlowNormals

def referenceEndpointCubeBaseLaw (H : PositiveHurst) (s : ℝ) : Measure EndpointCubeBaseSpace :=
  (fastEndpointReferenceLaw μ G b H s).prod independentSlowNormals

def actualEndpointCubeFlat (H : PositiveHurst) (s : ℝ) (ω : Ω) : EndpointCubeFlatSpace :=
  (actualEndpointCubeBase μ G b H s ω,actualSlowHeadSample μ G b H s ω)

def actualEndpointCubeFlatLaw (H : PositiveHurst) (s : ℝ) : Measure EndpointCubeFlatSpace :=
  μ.map (actualEndpointCubeFlat μ G b H s)

def referenceEndpointCubeFlatLaw (H : PositiveHurst) (s : ℝ) : Measure EndpointCubeFlatSpace :=
  (referenceEndpointCubeBaseLaw μ G b H s).prod independentSlowNormals

theorem measurable_actualEndpointCubeFlat (H : PositiveHurst) (s : ℝ) :
    Measurable (actualEndpointCubeFlat μ G b H s) :=
  (measurable_actualEndpointCubeBase μ G b H s).prodMk
    (measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _)

theorem actualEndpointCubeFlatLaw_as_raw_map (H : PositiveHurst) (s : ℝ) :
    actualEndpointCubeFlatLaw μ G b H s =
      (μ.map (exactStatePairSample μ G b H s)).map
        (flattenEndpointCubeEquiv ∘ rawEndpointCubeEquiv) := by
  have hm : Measurable (flattenEndpointCubeEquiv ∘ rawEndpointCubeEquiv) :=
    flattenEndpointCubeEquiv.measurable.comp rawEndpointCubeEquiv.measurable
  rw [Measure.map_map hm (measurable_exactStatePairSample μ G b H s)]
  have he : ((flattenEndpointCubeEquiv ∘ rawEndpointCubeEquiv) ∘ exactStatePairSample μ G b H s)
      =ᵐ[μ] actualEndpointCubeFlat μ G b H s :=
    (ae_actual_rawEndpointToCube μ G b H s).fun_comp flattenEndpointCubeEquiv
  exact (Measure.map_congr he).symm

def endpointCubeConditionalMap (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (W : Bool → RegressionSample → ℝ) (x : EndpointCubeFlatSpace) : EndpointCubeFlatSpace :=
  (x.1,fun i ↦ W i (diagonalRegressionBase H s x.1) +
    Real.sqrt (1-regressionMeanVariance H hs i) * x.2 i)

theorem measurable_endpointCubeConditionalMap (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) {W : Bool → RegressionSample → ℝ} (hW : ∀ i, Measurable (W i)) :
    Measurable (endpointCubeConditionalMap H hs W) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
    ((hW i).comp ((measurable_diagonalRegressionBase H s).comp measurable_fst)).add
      (((measurable_pi_apply i).comp measurable_snd).const_mul _))

theorem actualEndpointCubeFlatLaw_conditional_affine
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ W : Bool → RegressionSample → ℝ, (∀ i, Measurable (W i)) ∧
      (∀ i, W i ∘ regressionBaseSample μ G b H s =ᵐ[μ]
        isonormalSample μ G b (regressionMeanVector H hs i)) ∧
      actualEndpointCubeFlatLaw μ G b H s =
        ((actualEndpointCubeBaseLaw μ G b H s).prod independentSlowNormals).map
          (endpointCubeConditionalMap H hs W) := by
  obtain ⟨W,hW,hPull,hLaw⟩ := actualSlowEndpointExtended_affineLaw μ G b H hs hN
  refine ⟨W,hW,hPull,?_⟩
  let e := regressionDiagonalEquiv H hs
  let F : EndpointCubeFlatSpace → RegressionSample × (Bool → ℝ) := Prod.map e id
  let G' : RegressionSample × (Bool → ℝ) → EndpointCubeFlatSpace := Prod.map e.symm id
  let a := actualEndpointCubeFlatLaw μ G b H s
  let c := actualEndpointCubeBaseLaw μ G b H s
  letI : IsProbabilityMeasure independentSlowNormals := by
    unfold independentSlowNormals
    infer_instance
  letI : IsProbabilityMeasure c := by
    unfold c actualEndpointCubeBaseLaw
    letI : IsProbabilityMeasure (fastEndpointActualLaw μ G b H s) :=
      Measure.isProbabilityMeasure_map (measurable_fastEndpointActualMap μ G b H s).aemeasurable
    infer_instance
  let u := conditionalSlowMap W (fun i ↦ 1-regressionMeanVariance H hs i)
  have hmF : Measurable F := e.measurable.prodMap measurable_id
  have hmG : Measurable G' := e.symm.measurable.prodMap measurable_id
  have hMu : Measurable u := measurable_conditionalSlowMap hW _
  have hA : a.map F = actualSlowEndpointExtendedLaw μ G b H s := by
    change (μ.map (actualEndpointCubeFlat μ G b H s)).map F = _
    rw [Measure.map_map hmF (measurable_actualEndpointCubeFlat μ G b H s)]
    have he : F ∘ actualEndpointCubeFlat μ G b H s =ᵐ[μ]
        fun ω ↦ (regressionBaseSample μ G b H s ω,actualSlowHeadSample μ G b H s ω) := by
      filter_upwards [ae_actualEndpointCubeBase_recode μ G b H s] with ω hω
      exact Prod.ext hω rfl
    exact Measure.map_congr he
  have hC : c.map e = regressionBaseLaw μ G b H s :=
    (regressionBaseLaw_eq_actualCube_recode μ G b H hs).symm
  have hH : a.map F = ((c.prod independentSlowNormals).map F).map u := by
    rw [hA,hLaw,← Measure.map_prod_map _ _ e.measurable measurable_id,Measure.map_id,hC]
  have hBack : G' ∘ F = id := by
    funext z
    exact Prod.ext (e.symm_apply_apply z.1) rfl
  have hCond : G' ∘ (u ∘ F) = endpointCubeConditionalMap H hs W := by
    funext z
    exact Prod.ext (e.symm_apply_apply z.1) rfl
  have hLeft : (a.map F).map G' = a := by
    rw [Measure.map_map hmG hmF,hBack,Measure.map_id]
  have hRight : (((c.prod independentSlowNormals).map F).map u).map G' =
      (c.prod independentSlowNormals).map (endpointCubeConditionalMap H hs W) := by
    rw [Measure.map_map hMu hmF,Measure.map_map hmG (hMu.comp hmF),hCond]
  exact hLeft.symm.trans ((congrArg (Measure.map G') hH).trans hRight)

#print axioms actualEndpointCubeFlatLaw_as_raw_map
#print axioms actualEndpointCubeFlatLaw_conditional_affine

end PositiveHurstFBM
