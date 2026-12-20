import FBMEndpointReferenceGeometry
import FBMRegressionBaseProduct
import FBMMarkovPathSkeleton

/-!
The synthetic orthonormal reference cube is exactly the product law of
two independent copies of the *actual one-time stationary state*, after
undoing only the two-by-two fast rotations coordinate by coordinate.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def rotatedReferenceFast (H : PositiveHurst) (s : ℝ) (t : Bool) (k : Channel) : WhiteChannels :=
  (Real.sqrt 2)⁻¹ • (if t then fastDiagNormalized H s (true,k)-fastDiagNormalized H s (false,k)
    else fastDiagNormalized H s (true,k)+fastDiagNormalized H s (false,k))

def referenceRawEndpointVector (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (t : Bool) : LatentCoordinate → WhiteChannels
  | .inl i => slowReferenceVector H hs (t,i)
  | .inr k => rotatedReferenceFast H s t k

theorem rotatedReferenceFast_orthonormal (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    Orthonormal ℝ (fun p : Bool × Channel ↦ rotatedReferenceFast H s p.1 p.2) := by
  apply orthonormal_iff_ite.mpr
  rintro ⟨e,k⟩ ⟨f,l⟩
  have h := orthonormal_iff_ite.mp (fastDiagNormalized_orthonormal H hs)
  have hPP : ⟪fastDiagNormalized H s (true,k),fastDiagNormalized H s (true,l)⟫_ℝ =
      if k = l then 1 else 0 := by simpa using h (true,k) (true,l)
  have hMM : ⟪fastDiagNormalized H s (false,k),fastDiagNormalized H s (false,l)⟫_ℝ =
      if k = l then 1 else 0 := by simpa using h (false,k) (false,l)
  have hPM : ⟪fastDiagNormalized H s (true,k),fastDiagNormalized H s (false,l)⟫_ℝ = 0 := by
    simpa using h (true,k) (false,l)
  have hMP : ⟪fastDiagNormalized H s (false,k),fastDiagNormalized H s (true,l)⟫_ℝ = 0 := by
    simpa using h (false,k) (true,l)
  have hScale : ((Real.sqrt (2 : ℝ))⁻¹)^2 = 1/2 := by rw [inv_pow,Real.sq_sqrt (by norm_num),one_div]
  cases e <;> cases f <;>
    simp only [rotatedReferenceFast,Bool.false_eq_true,if_true,if_false,
      inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,hPP,hMM,hPM,hMP] <;>
    by_cases he : k = l <;> simp [he] <;> nlinarith only [hScale]

theorem referenceRawEndpointVector_inner (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (t u : Bool) (i j : LatentCoordinate) :
    ⟪referenceRawEndpointVector H hs t i,referenceRawEndpointVector H hs u j⟫_ℝ =
      if (t,i) = (u,j) then 1 else 0 := by
  rcases i with i|k <;> rcases j with j|l
  · simpa only [referenceRawEndpointVector,Prod.mk.injEq,Sum.inl.injEq] using
      (orthonormal_iff_ite.mp (slowReferenceVector_orthonormal H hs hN)) (t,i) (u,j)
  · cases u <;> simp [referenceRawEndpointVector,rotatedReferenceFast,real_inner_smul_right,
      inner_add_right,inner_sub_right,slowReferenceVector_orthogonal_fastDiag H hs hN]
  · rw [real_inner_comm]
    cases t <;> simp [referenceRawEndpointVector,rotatedReferenceFast,real_inner_smul_right,
      inner_add_right,inner_sub_right,slowReferenceVector_orthogonal_fastDiag H hs hN]
  · simpa only [referenceRawEndpointVector,Prod.mk.injEq,Sum.inr.injEq] using
      (orthonormal_iff_ite.mp (rotatedReferenceFast_orthonormal H hs)) (t,k) (u,l)

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def referenceEndpointCubeSample (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (ω : Ω) :
    GaussianEndpointCube :=
  (fastEndpointReferenceMap μ G b H s ω,
    (fun i ↦ isonormalSample μ G b (slowReferenceVector H hs (false,i)) ω),
    (fun i ↦ isonormalSample μ G b (slowReferenceVector H hs (true,i)) ω))

theorem referenceEndpointCubeSample_product (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) :
    μ.map (referenceEndpointCubeSample μ G b H hs) =
      (fastEndpointReferenceLaw μ G b H s).prod (independentSlowNormals.prod independentSlowNormals) := by
  let F := fastEndpointReferenceMap μ G b H s
  let S (ω : Ω) (i : Bool × Bool) := isonormalSample μ G b (slowReferenceVector H hs i) ω
  let Z (z : Bool × Bool → ℝ) := ((fun i ↦ z (false,i)),(fun i ↦ z (true,i)))
  have hF : Measurable F := measurable_fastEndpointReferenceMap μ G b H s
  have hS : Measurable S := measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _
  have hZ : Measurable Z :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hCross (k : FastDiagonalIndex) (i : Bool × Bool) :
      ⟪fastDiagNormalized H s k,slowReferenceVector H hs i⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (slowReferenceVector_orthogonal_fastDiag H hs hN i k)
  have hFS : μ.map (fun ω ↦ (F ω,S ω)) = (μ.map F).prod (μ.map S) :=
    white_orthogonal_family_product μ G b _ _ hCross
  have hA (t : Bool) : μ.map (fun ω i ↦ S ω (t,i)) = independentSlowNormals := by
    exact isonormal_orthonormal_finite_product μ G b
      ((slowReferenceVector_orthonormal H hs hN).comp (Prod.mk t) (fun _ _ h ↦ congrArg Prod.snd h))
  have hBoth : (μ.map S).map Z = independentSlowNormals.prod independentSlowNormals := by
    rw [Measure.map_map hZ hS]
    have hOpp (i j : Bool) :
        ⟪slowReferenceVector H hs (false,i),slowReferenceVector H hs (true,j)⟫_ℝ = 0 := by
      simpa using (orthonormal_iff_ite.mp (slowReferenceVector_orthonormal H hs hN)) (false,i) (true,j)
    have hSplit : μ.map (Z ∘ S) =
        (μ.map (fun ω i ↦ S ω (false,i))).prod (μ.map (fun ω i ↦ S ω (true,i))) :=
      white_orthogonal_family_product μ G b _ _ hOpp
    exact hSplit.trans (congrArg₂ Measure.prod (hA false) (hA true))
  have hComp := congrArg (Measure.map (Prod.map id Z)) hFS
  rw [Measure.map_map (measurable_id.prodMap hZ) (hF.prodMk hS),
    ← Measure.map_prod_map _ _ measurable_id hZ,Measure.map_id,hBoth] at hComp
  exact hComp

theorem ae_referenceEndpointCubeRaw (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    cubeToRawEndpoint ∘ referenceEndpointCubeSample μ G b H hs =ᵐ[μ]
      fun ω ↦
        (unpackLatentState (fun i ↦ isonormalSample μ G b (referenceRawEndpointVector H hs false i) ω),
         unpackLatentState (fun i ↦ isonormalSample μ G b (referenceRawEndpointVector H hs true i) ω)) := by
  have h (t : Bool) (k : Channel) :
      isonormalSample μ G b (rotatedReferenceFast H s t k) =ᵐ[μ]
        fun ω ↦ endpointFastDiag (!t) (fastEndpointReferenceMap μ G b H s ω (true,k))
          (fastEndpointReferenceMap μ G b H s ω (false,k)) := by
    cases t
    · exact ae_endpointFastDiag μ G b true _ _
    · exact ae_endpointFastDiag μ G b false _ _
  have hAll (p : Bool × Channel) := h p.1 p.2
  filter_upwards [ae_all_iff.mpr hAll] with ω hω
  apply Prod.ext
  · apply Prod.ext; · rfl
    apply Prod.ext; · rfl
    funext i n
    exact (hω (false,(i,n))).symm
  · apply Prod.ext; · rfl
    apply Prod.ext; · rfl
    funext i n
    exact (hω (true,(i,n))).symm

theorem referenceEndpointCubeRaw_law (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) :
    ((fastEndpointReferenceLaw μ G b H s).prod (independentSlowNormals.prod independentSlowNormals)).map
      cubeToRawEndpoint = (stationaryEndpointLaw μ G b H).prod (stationaryEndpointLaw μ G b H) := by
  let V (t : Bool) (ω : Ω) (i : LatentCoordinate) :=
    isonormalSample μ G b (referenceRawEndpointVector H hs t i) ω
  have hV (t : Bool) : Measurable (V t) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _
  have hCross (i j : LatentCoordinate) :
      ⟪referenceRawEndpointVector H hs false i,referenceRawEndpointVector H hs true j⟫_ℝ = 0 := by
    simpa using referenceRawEndpointVector_inner H hs hN false true i j
  have hProd : μ.map (fun ω ↦ (V false ω,V true ω)) = (μ.map (V false)).prod (μ.map (V true)) :=
    white_orthogonal_family_product μ G b _ _ hCross
  have hState (t : Bool) : (μ.map (V t)).map unpackLatentState = stationaryEndpointLaw μ G b H := by
    have hEq := white_family_equal_covariance_map μ G b (referenceRawEndpointVector H hs t)
      (latentVector H 0) (fun i j ↦ by
        rw [referenceRawEndpointVector_inner H hs hN]
        simpa using ((orthonormal_iff_ite.mp (latent_orthonormal H 0)) i j).symm)
    change μ.map (V t) = μ.map (sampledLatentCoordinates μ G b H 0) at hEq
    have hmL : Measurable (sampledLatentCoordinates μ G b H 0) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _
    rw [hEq,Measure.map_map measurable_unpackLatentState hmL]
    rfl
  have hSample : Measurable (referenceEndpointCubeSample μ G b H hs) :=
    (measurable_fastEndpointReferenceMap μ G b H s).prodMk
      ((measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _).prodMk
        (measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _))
  rw [← referenceEndpointCubeSample_product μ G b H hs hN,
    Measure.map_map measurable_cubeToRawEndpoint hSample,
    Measure.map_congr (ae_referenceEndpointCubeRaw μ G b H hs)]
  change μ.map ((Prod.map unpackLatentState unpackLatentState) ∘ (fun ω ↦ (V false ω,V true ω))) = _
  rw [← Measure.map_map (measurable_unpackLatentState.prodMap measurable_unpackLatentState)
    ((hV false).prodMk (hV true)),hProd,← Measure.map_prod_map _ _ measurable_unpackLatentState
    measurable_unpackLatentState,hState false,hState true]

#print axioms referenceEndpointCubeSample_product
#print axioms referenceEndpointCubeRaw_law

end PositiveHurstFBM
