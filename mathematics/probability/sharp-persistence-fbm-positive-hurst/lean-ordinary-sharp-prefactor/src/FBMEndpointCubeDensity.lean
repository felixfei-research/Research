import FBMEndpointCubeConditional
import FBMFastBlockThirdMomentLaw
import FBMSlowPairBoolean

/-!
Strictly positive L² likelihood of the full actual two-endpoint Gaussian
cube: both infinite fast lists, both old slow heads, both new slow heads.
The fast L³ norm and the two actual Gaussian mean moments are combined
under their correct measures, with no independence of the means needed.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

private theorem endpointCubeBase_positive_weight
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ P : EndpointCubeBaseSpace → ℝ, Measurable P ∧ (∀ x, 0 ≤ P x) ∧
      Integrable (fun x ↦ (P x)^3) (referenceEndpointCubeBaseLaw μ G b H s) ∧
      (∀ᵐ x ∂referenceEndpointCubeBaseLaw μ G b H s, 0 < P x) ∧
      actualEndpointCubeBaseLaw μ G b H s =
        (referenceEndpointCubeBaseLaw μ G b H s).withDensity (fun x ↦ ENNReal.ofReal (P x)) := by
  obtain ⟨p,hp,hp3,hpPos,hpLaw⟩ := fastEndpointBlock_positive_L3_density μ G b H hs hN
  let γ := independentSlowNormals
  letI : IsProbabilityMeasure γ := by unfold γ independentSlowNormals; infer_instance
  let m := fastEndpointReferenceLaw μ G b H s
  letI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map
    (measurable_fastEndpointReferenceMap μ G b H s).aemeasurable
  let baseR := referenceEndpointCubeBaseLaw μ G b H s
  let baseA := actualEndpointCubeBaseLaw μ G b H s
  let pClamp (x : FastCoordinateSpace) : ℝ := max (p x) 0
  have hpClamp : Measurable pClamp := hp.max measurable_const
  have hpClamp₀ (x : FastCoordinateSpace) : 0 ≤ pClamp x := le_max_right _ _
  have hpEq : pClamp =ᵐ[m] p := by
    filter_upwards [hpPos] with x hx
    exact max_eq_left hx.le
  have hpClampMem : MemLp pClamp 3 m := (memLp_congr_ae hpEq).2 hp3
  have hpClamp3 : Integrable (fun x ↦ (pClamp x)^3) m := by
    simpa only [Real.norm_of_nonneg (hpClamp₀ _)] using hpClampMem.integrable_norm_pow' (p := 3)
  have hpClampLaw : fastEndpointActualLaw μ G b H s =
      m.withDensity (fun x ↦ ENNReal.ofReal (pClamp x)) := by
    rw [hpLaw]
    exact withDensity_congr_ae (hpEq.fun_comp ENNReal.ofReal).symm
  let P (x : EndpointCubeBaseSpace) : ℝ := pClamp x.1
  have hP : Measurable P := hpClamp.comp measurable_fst
  have hP₀ (x : EndpointCubeBaseSpace) : 0 ≤ P x := hpClamp₀ x.1
  have hP3 : Integrable (fun x ↦ (P x)^3) baseR := hpClamp3.comp_fst γ
  have hPDens : baseA = baseR.withDensity (fun x ↦ ENNReal.ofReal (P x)) := by
    change (fastEndpointActualLaw μ G b H s).prod γ = (m.prod γ).withDensity _
    rw [hpClampLaw,prod_withDensity_left hpClamp.ennreal_ofReal]
  have hPPos : ∀ᵐ x ∂baseR, 0 < P x := by
    have he : ∀ᵐ x ∂m, 0 < pClamp x := by
      filter_upwards [hpPos,hpEq] with x hx he
      simpa only [he] using hx
    exact (measurePreserving_fst (μ := m) (ν := γ)).quasiMeasurePreserving.ae he
  exact ⟨P,hP,hP₀,hP3,hPPos,hPDens⟩

private def cubeConditionalProfile (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (W : Bool → RegressionSample → ℝ) (i : Bool) (x : EndpointCubeBaseSpace) : ℝ :=
  slowSquarePrefactor (1-regressionMeanVariance H hs i) *
    Real.exp ((W i (diagonalRegressionBase H s x))^2/(2-(1-regressionMeanVariance H hs i)))

private theorem cubeConditionalProfile_measurable (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) {W : Bool → RegressionSample → ℝ} (hW : ∀ i, Measurable (W i)) (i : Bool) :
    Measurable (cubeConditionalProfile H hs W i) := by
  have hMi : Measurable (fun x : EndpointCubeBaseSpace ↦ W i (diagonalRegressionBase H s x)) :=
    (hW i).comp (measurable_diagonalRegressionBase H s)
  exact (((hMi.pow_const 2).div_const _).exp.const_mul _)

private theorem cubeConditionalProfile_fourth_integrable
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8)
    {W : Bool → RegressionSample → ℝ} (hW : ∀ i, Measurable (W i))
    (hPull : ∀ i, W i ∘ regressionBaseSample μ G b H s =ᵐ[μ]
      isonormalSample μ G b (regressionMeanVector H hs i)) (i : Bool) :
    Integrable (fun x ↦ (cubeConditionalProfile H hs W i x)^4)
      (actualEndpointCubeBaseLaw μ G b H s) := by
  let A := actualEndpointCubeBaseLaw μ G b H s
  let M (x : EndpointCubeBaseSpace) := W i (diagonalRegressionBase H s x)
  let c := regressionMeanVariance H hs i
  have hc₀ : 0 ≤ c := sq_nonneg _
  have hM : Measurable M := (hW i).comp (measurable_diagonalRegressionBase H s)
  have hLaw : A.map M = gaussianReal 0 ⟨c,hc₀⟩ := by
    change A.map (W i ∘ diagonalRegressionBase H s) = _
    rw [← Measure.map_map (hW i) (measurable_diagonalRegressionBase H s)]
    have he : A.map (diagonalRegressionBase H s) = regressionBaseLaw μ G b H s :=
      (regressionBaseLaw_eq_actualCube_recode μ G b H hs).symm
    rw [he]
    exact actualSlowMean_marginal μ G b H hs i (hW i) (hPull i)
  have hInt : Integrable (fun a ↦ (slowSquarePrefactor (1-c)*Real.exp (a^2/(1+c)))^4)
      (A.map M) := by
    rw [hLaw]
    exact slowSecondMomentProfile_fourth_integrable hc₀
      (regressionMeanVariance_lt_one_ninth H hs hN i)
  have hComp := hInt.comp_measurable hM
  change Integrable (fun x ↦ (slowSquarePrefactor (1-c)*Real.exp ((M x)^2/(1+c)))^4)
    A at hComp
  change Integrable (fun x ↦ (slowSquarePrefactor (1-c)*Real.exp ((M x)^2/(2-(1-c))))^4) A
  rw [show 2-(1-c) = 1+c by ring]
  exact hComp

private def cubeConditionalMean (H : PositiveHurst) (s : ℝ)
    (W : Bool → RegressionSample → ℝ) (i : Bool) (x : EndpointCubeBaseSpace) : ℝ :=
  W i (diagonalRegressionBase H s x)

private def cubeConditionalVar (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (i : Bool) : ℝ :=
  1-regressionMeanVariance H hs i

private theorem cubeVar_pos (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (i : Bool) :
    0 < cubeConditionalVar H hs i := by
  unfold cubeConditionalVar
  linarith [regressionMeanVariance_lt_one_ninth H hs hN i]

private theorem cubeVar_lt_two (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (i : Bool) :
    cubeConditionalVar H hs i < 2 := by
  have h : 0 ≤ regressionMeanVariance H hs i := sq_nonneg _
  unfold cubeConditionalVar
  linarith

private def cubeConditionalQ (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (W : Bool → RegressionSample → ℝ) (z : EndpointCubeFlatSpace) : ℝ :=
  slowPairLikelihood (cubeConditionalMean H s W true z.1) (cubeConditionalMean H s W false z.1)
    (cubeConditionalVar H hs true) (cubeConditionalVar H hs false) (boolSlowPairEquiv z.2)

private def cubeSecondProfile (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (W : Bool → RegressionSample → ℝ) (x : EndpointCubeBaseSpace) : ℝ :=
  cubeConditionalProfile H hs W true x * cubeConditionalProfile H hs W false x

private theorem cubeConditionalQ_measurable (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    {W : Bool → RegressionSample → ℝ} (hW : ∀ i, Measurable (W i)) :
    Measurable (cubeConditionalQ H hs W) := by
  let a (i : Bool) (z : EndpointCubeFlatSpace) := cubeConditionalMean H s W i z.1
  let y (i : Bool) (z : EndpointCubeFlatSpace) := z.2 i
  have ha (i : Bool) : Measurable (a i) :=
    ((hW i).comp (measurable_diagonalRegressionBase H s)).comp measurable_fst
  have hy (i : Bool) : Measurable (y i) := (measurable_pi_apply i).comp measurable_snd
  let q1 (z : EndpointCubeFlatSpace) := shiftedNormalLikelihood (a true z) (cubeConditionalVar H hs true) (y true z)
  let q2 (z : EndpointCubeFlatSpace) := shiftedNormalLikelihood (a false z) (cubeConditionalVar H hs false) (y false z)
  have hq1 : Measurable q1 := measurable_shiftedNormalLikelihood_apply (ha true) (hy true) _
  have hq2 : Measurable q2 := measurable_shiftedNormalLikelihood_apply (ha false) (hy false) _
  change Measurable (fun z : EndpointCubeFlatSpace ↦ q1 z*q2 z)
  exact hq1.mul hq2

private theorem cubeConditionalQ_pos (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (W : Bool → RegressionSample → ℝ)
    (z : EndpointCubeFlatSpace) : 0 < cubeConditionalQ H hs W z :=
  mul_pos (shiftedNormalLikelihood_pos _ (cubeVar_pos H hs hN true) _)
    (shiftedNormalLikelihood_pos _ (cubeVar_pos H hs hN false) _)

private theorem cubeConditionalQ_row_integrable (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (W : Bool → RegressionSample → ℝ)
    (x : EndpointCubeBaseSpace) :
    Integrable (fun y ↦ (cubeConditionalQ H hs W (x,y))^2) independentSlowNormals :=
  slowPairBoolLikelihood_sq_integrable (fun i ↦ cubeConditionalMean H s W i x)
    (cubeConditionalVar H hs) (cubeVar_pos H hs hN) (cubeVar_lt_two H hs)

private theorem cubeConditionalQ_row_eq (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (W : Bool → RegressionSample → ℝ)
    (x : EndpointCubeBaseSpace) :
    cubeSecondProfile H hs W x =
      ∫ y, (cubeConditionalQ H hs W (x,y))^2 ∂independentSlowNormals :=
  (integral_slowPairBoolLikelihood_sq (fun i ↦ cubeConditionalMean H s W i x)
    (cubeConditionalVar H hs) (cubeVar_pos H hs hN) (cubeVar_lt_two H hs)).symm

private theorem cubeSecondProfile_memLp (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8)
    {W : Bool → RegressionSample → ℝ} (hW : ∀ i, Measurable (W i))
    (hPull : ∀ i, W i ∘ regressionBaseSample μ G b H s =ᵐ[μ]
      isonormalSample μ G b (regressionMeanVector H hs i)) :
    MemLp (cubeSecondProfile H hs W) 2 (actualEndpointCubeBaseLaw μ G b H s) := by
  let J := cubeConditionalProfile H hs W
  let A := actualEndpointCubeBaseLaw μ G b H s
  have hJ (i : Bool) : Measurable (J i) := cubeConditionalProfile_measurable H hs hW i
  have hM2 (i : Bool) : MemLp (fun x ↦ (J i x)^2) 2 A := by
    apply (memLp_two_iff_integrable_sq ((hJ i).pow_const 2).aestronglyMeasurable).mpr
    have he : (fun x ↦ ((J i x)^2)^2) = (fun x ↦ (J i x)^4) := by funext x; ring
    rw [he]
    exact cubeConditionalProfile_fourth_integrable μ G b H hs hN hW hPull i
  have hJM : Measurable (cubeSecondProfile H hs W) := (hJ true).mul (hJ false)
  apply (memLp_two_iff_integrable_sq hJM.aestronglyMeasurable).mpr
  have he : (fun x ↦ (cubeSecondProfile H hs W x)^2) =
      (fun x ↦ (J true x)^2)*(fun x ↦ (J false x)^2) := by
    funext x
    exact mul_pow _ _ _
  rw [he]
  exact (hM2 true).integrable_mul (hM2 false)

private theorem cubeConditionalMap_density (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8)
    {W : Bool → RegressionSample → ℝ} (hW : ∀ i, Measurable (W i)) :
    ((actualEndpointCubeBaseLaw μ G b H s).prod independentSlowNormals).map
      (endpointCubeConditionalMap H hs W) =
      ((actualEndpointCubeBaseLaw μ G b H s).prod independentSlowNormals).withDensity
        (fun z ↦ ENNReal.ofReal (cubeConditionalQ H hs W z)) := by
  let A := actualEndpointCubeBaseLaw μ G b H s
  let γ := independentSlowNormals
  letI : IsProbabilityMeasure γ := by unfold γ independentSlowNormals; infer_instance
  let F (z : EndpointCubeFlatSpace) := (endpointCubeConditionalMap H hs W z).2
  have hF : Measurable F := measurable_snd.comp (measurable_endpointCubeConditionalMap H hs hW)
  have hFiber (x : EndpointCubeBaseSpace) :
      γ.map (fun y ↦ F (x,y)) =
        γ.withDensity (fun y ↦ ENNReal.ofReal (cubeConditionalQ H hs W (x,y))) :=
    slowPairBoolAffine_density (fun i ↦ cubeConditionalMean H s W i x)
      (cubeConditionalVar H hs) (cubeVar_pos H hs hN)
  change (A.prod γ).map (fun z ↦ (z.1,F z)) =
    (A.prod γ).withDensity (fun z ↦ ENNReal.ofReal (cubeConditionalQ H hs W z))
  exact endpoint_conditional_prod_map_withDensity A γ hF
    (cubeConditionalQ_measurable H hs hW).ennreal_ofReal hFiber

theorem actualEndpointCubeFlatLaw_positive_L2_density
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ w : EndpointCubeFlatSpace → ℝ, Measurable w ∧
      MemLp w 2 (referenceEndpointCubeFlatLaw μ G b H s) ∧
      (∀ z, 0 ≤ w z) ∧
      (∀ᵐ z ∂referenceEndpointCubeFlatLaw μ G b H s, 0 < w z) ∧
      actualEndpointCubeFlatLaw μ G b H s =
        (referenceEndpointCubeFlatLaw μ G b H s).withDensity (fun z ↦ ENNReal.ofReal (w z)) := by
  obtain ⟨P,hP,hP₀,hP3,hPPos,hPDens⟩ := endpointCubeBase_positive_weight μ G b H hs hN
  obtain ⟨W,hW,hPull,hCond⟩ := actualEndpointCubeFlatLaw_conditional_affine μ G b H hs hN
  let q := cubeConditionalQ H hs W
  let JPair := cubeSecondProfile H hs W
  have hq : Measurable q := cubeConditionalQ_measurable H hs hW
  have hqPos : ∀ z, 0 < q z := cubeConditionalQ_pos H hs hN W
  have hJM : Measurable JPair :=
    (cubeConditionalProfile_measurable H hs hW true).mul
      (cubeConditionalProfile_measurable H hs hW false)
  have hJ2 := cubeSecondProfile_memLp μ G b H hs hN hW hPull
  have hRow := cubeConditionalQ_row_integrable H hs hN W
  have hRowEq := cubeConditionalQ_row_eq H hs hN W
  have hQlaw := hCond.trans (cubeConditionalMap_density μ G b H hs hN hW)
  let γ := independentSlowNormals
  letI : IsProbabilityMeasure γ := by unfold γ independentSlowNormals; infer_instance
  let baseR := referenceEndpointCubeBaseLaw μ G b H s
  let d (z : EndpointCubeFlatSpace) := P z.1*q z
  have hd : Measurable d := (hP.comp measurable_fst).mul hq
  have hd₀ (z : EndpointCubeFlatSpace) : 0 ≤ d z := mul_nonneg (hP₀ z.1) (hqPos z).le
  have hd2 : MemLp d 2 (baseR.prod γ) :=
    endpoint_density_L2_of_L3_and_conditional_square baseR γ hP hP₀ hP3 hq hRow hJM hRowEq
      (hPDens ▸ hJ2)
  have hdPos : ∀ᵐ z ∂baseR.prod γ, 0 < d z := by
    filter_upwards [(measurePreserving_fst (μ := baseR) (ν := γ)).quasiMeasurePreserving.ae hPPos]
      with z hz
    exact mul_pos hz (hqPos z)
  refine ⟨d,hd,hd2,hd₀,hdPos,?_⟩
  change actualEndpointCubeFlatLaw μ G b H s = (baseR.prod γ).withDensity (fun z ↦ ENNReal.ofReal (d z))
  rw [hQlaw,hPDens,prod_withDensity_left hP.ennreal_ofReal]
  have hmP : Measurable (fun z : EndpointCubeFlatSpace ↦ ENNReal.ofReal (P z.1)) :=
    (hP.comp measurable_fst).ennreal_ofReal
  rw [← withDensity_mul (baseR.prod γ) hmP hq.ennreal_ofReal]
  have hDenseEq :
      (fun z : EndpointCubeFlatSpace ↦ ENNReal.ofReal (P z.1)*ENNReal.ofReal (q z)) =
        (fun z : EndpointCubeFlatSpace ↦ ENNReal.ofReal (d z)) := by
    funext z
    exact (ENNReal.ofReal_mul (hP₀ z.1)).symm
  exact congrArg (Measure.withDensity (baseR.prod γ)) hDenseEq

#print axioms endpointCubeBase_positive_weight
#print axioms cubeConditionalProfile_fourth_integrable
#print axioms cubeConditionalQ_row_eq
#print axioms cubeSecondProfile_memLp
#print axioms cubeConditionalMap_density
#print axioms actualEndpointCubeFlatLaw_positive_L2_density

end PositiveHurstFBM
