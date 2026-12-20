import FBMBridgePath

/-!
Actual stationary whitened state: its H-slow head is a standard normal
independent of all the other real state coordinates (including infinitely
many fast coordinates). This supplies the genuine product-head marginal
used by the one-coordinate history translation; no stationarity/Markov
coupling with future innovations is assumed or asserted here.
-/

noncomputable section
set_option maxHeartbeats 600000
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def unpackLatentState (x : LatentCoordinate → ℝ) : State :=
  (x (.inl true), x (.inl false), fun i n ↦ x (.inr (i,n)))

theorem measurable_unpackLatentState : Measurable unpackLatentState := by
  unfold unpackLatentState
  exact (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
    (measurable_pi_iff.mpr (fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)))

variable {Ω I : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)

def latentStateSample (H : PositiveHurst) (t : ℝ) (ω : Ω) : State :=
  unpackLatentState (fun i ↦ isonormalSample μ G b (latentVector H t i) ω)

theorem measurable_latentStateSample (H : PositiveHurst) (t : ℝ) :
    Measurable (latentStateSample μ G b H t) :=
  measurable_unpackLatentState.comp (measurable_pi_iff.mpr (fun _ ↦ measurable_isonormalSample μ G b _))

def latentStateRest (H : PositiveHurst) (t : ℝ) (ω : Ω) : Rest :=
  (latentStateSample μ G b H t ω).2

theorem measurable_latentStateRest (H : PositiveHurst) (t : ℝ) :
    Measurable (latentStateRest μ G b H t) :=
  measurable_snd.comp (measurable_latentStateSample μ G b H t)

private theorem ae_isonormalSample_zero :
    isonormalSample μ G b 0 =ᵐ[μ] (fun _ ↦ 0) := by
  have h := ae_isonormalSample μ G b (0 : WhiteChannels)
  rw [map_zero] at h
  exact h.trans (Lp.coeFn_zero ℝ 2 μ)

theorem latentState_product_head [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (t : ℝ) :
    μ.map (latentStateSample μ G b H t) =
      (gaussianReal 0 1).prod (μ.map (latentStateRest μ G b H t)) := by
  let h := latentVector H t (.inl true)
  let P := bridgeGaussianProduct μ
  let γ := gaussianReal 0 1
  let f := latentStateRest μ G b H t
  let X : Ω × ℝ → State :=
    fun ω ↦ unpackLatentState (fun i ↦ resampledBridge μ G b h (latentVector H t i) ω)
  let Y : Ω × ℝ → State := fun ω ↦ (ω.2, f ω.1)
  have hNorm : ‖h‖ = 1 := (latent_orthonormal H t).1 (.inl true)
  have hh : h ≠ 0 := norm_ne_zero_iff.mp (by rw [hNorm]; exact one_ne_zero)
  have hLaw := resampledBridge_joint_law μ G b h hh (latentVector H t)
  have hX : P.map X = μ.map (latentStateSample μ G b H t) := by
    have hM := congrArg (Measure.map unpackLatentState) hLaw
    rw [Measure.map_map measurable_unpackLatentState
      (measurable_pi_iff.mpr (fun _ ↦ measurable_resampledBridge μ G b h _)),
      Measure.map_map measurable_unpackLatentState
      (measurable_pi_iff.mpr (fun _ ↦ measurable_isonormalSample μ G b _))] at hM
    exact hM
  have hc : bridgeCoeff h h = 1 := by
    change ⟪h,h⟫_ℝ/‖h‖ = 1
    simp [real_inner_self_eq_norm_sq,hNorm]
  have hr : bridgeResidual h h = 0 := by
    change h - (bridgeCoeff h h / ‖h‖) • h = 0
    simp [hc,hNorm]
  have h0 := (measurePreserving_fst (μ := μ) (ν := γ)).quasiMeasurePreserving.ae_eq_comp
    (ae_isonormalSample_zero μ G b)
  have hEq : X =ᵐ[P] Y := by
    filter_upwards [h0] with ω hω
    have he : resampledBridge μ G b h h ω = ω.2 := by
      unfold resampledBridge
      rw [hr,hc,one_mul]
      exact (congrArg (fun u : ℝ ↦ u + ω.2) hω).trans (zero_add ω.2)
    have hrest (i : LatentCoordinate) (hi : i ≠ .inl true) :
        resampledBridge μ G b h (latentVector H t i) ω =
          isonormalSample μ G b (latentVector H t i) ω.1 :=
      resampledBridge_invisible μ G b h _ ((latent_orthonormal H t).inner_eq_zero hi) ω
    change (resampledBridge μ G b h h ω,
      resampledBridge μ G b h (latentVector H t (.inl false)) ω,
      fun i n ↦ resampledBridge μ G b h (latentVector H t (.inr (i,n))) ω) = (ω.2,
      isonormalSample μ G b (latentVector H t (.inl false)) ω.1,
      fun i n ↦ isonormalSample μ G b (latentVector H t (.inr (i,n))) ω.1)
    have hff : (fun i n ↦ resampledBridge μ G b h (latentVector H t (.inr (i,n))) ω) =
        (fun i n ↦ isonormalSample μ G b (latentVector H t (.inr (i,n))) ω.1) := by
      funext i n
      exact hrest (.inr (i,n)) (by simp)
    rw [he,hrest (.inl false) (by decide),hff]
  rw [← hX, Measure.map_congr hEq]
  have hfm : Measurable f := measurable_latentStateRest μ G b H t
  change (μ.prod γ).map ((Prod.map id f) ∘ Prod.swap) = γ.prod (μ.map f)
  rw [← Measure.map_map (measurable_id.prodMap hfm) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map γ μ measurable_id hfm, Measure.map_id]

private theorem latentState_finite_normal [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (t : ℝ) (s : Finset LatentCoordinate) (c : s → ℝ) :
    μ.map (fun ω ↦ ∑ i : s, c i * isonormalSample μ G b (latentVector H t (i : LatentCoordinate)) ω) =
      gaussianReal 0 ⟨‖∑ i : s, c i • (lp.single 2 (i : LatentCoordinate) (1 : ℝ) : LatentCoeff)‖^2,sq_nonneg _⟩ := by
  let z : LatentCoeff := ∑ i : s, c i • (lp.single 2 (i : LatentCoordinate) (1 : ℝ) : LatentCoeff)
  have ha : ∀ᵐ ω ∂μ, ∀ j : s,
      isonormalSample μ G b (latentVector H t (j : LatentCoordinate)) ω =
      latentWhiteRealization μ G b (latentVector H t (j : LatentCoordinate)) ω :=
    ae_all_iff.mpr (fun j ↦ ae_isonormalSample μ G b (latentVector H t (j : LatentCoordinate)))
  have he :
      (fun ω ↦ ∑ j : s, c j * isonormalSample μ G b (latentVector H t (j : LatentCoordinate)) ω) =ᵐ[μ]
      (fun ω ↦ ∑ j : s, c j * latentWhiteRealization μ G b (latentVector H t (j : LatentCoordinate)) ω) := by
    filter_upwards [ha] with ω hω
    simp_rw [hω]
  have hZ : ∑ i : s, c i • latentVector H t (i : LatentCoordinate) = stateFrame H t z := by
    simp [z,map_sum,map_smul]
  rw [Measure.map_congr he,
    latent_finite_linear_law μ G b H (fun j : s ↦ (t,(j : LatentCoordinate))) c Finset.univ]
  change gaussianReal 0 ⟨‖∑ i : s, c i • latentVector H t (i : LatentCoordinate)‖^2,sq_nonneg _⟩ =
    gaussianReal 0 ⟨‖z‖^2,sq_nonneg _⟩
  rw [hZ,LinearIsometry.norm_map]

theorem latentState_same_marginal [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (u v : ℝ) :
    μ.map (latentStateSample μ G b H u) = μ.map (latentStateSample μ G b H v) := by
  let X (t : ℝ) (i : LatentCoordinate) := isonormalSample μ G b (latentVector H t i)
  have hX (t : ℝ) (i : LatentCoordinate) : Measurable (X t i) :=
    measurable_isonormalSample μ G b _
  have hW := clock_law_from_finite_restrictions μ μ (X u) (X v) (hX u) (hX v) (fun s ↦
    finite_vector_law_from_linear μ μ (fun j : s ↦ X u j) (fun j : s ↦ X v j)
      (fun j ↦ hX u j) (fun j ↦ hX v j)
      (fun c ↦ (latentState_finite_normal μ G b H u s c).trans (latentState_finite_normal μ G b H v s c).symm))
  have hMap := congrArg (Measure.map unpackLatentState) hW
  rw [Measure.map_map measurable_unpackLatentState (measurable_pi_iff.mpr (hX u)),
    Measure.map_map measurable_unpackLatentState (measurable_pi_iff.mpr (hX v))] at hMap
  exact hMap

variable {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsFiniteMeasure ν]

theorem lampertiModified_standard_normal [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) (t : ℝ) :
    μ.map (lampertiModified μ G b H t) = gaussianReal 0 1 := by
  have hE : 2*H.h ≠ 0 := (mul_pos zero_lt_two H.hpos).ne'
  have hv : ‖aggregateX H t‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, lamperti_covariance_exact]
    norm_num [Real.zero_rpow hE]
  rw [Measure.map_congr (ae_lampertiModified_isonormal μ ν G b H R t),isonormalSample_law]
  congr 1
  exact Subtype.ext hv

theorem lampertiModified_no_endpoint_atom [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) (t : ℝ) :
    μ {ω | lampertiModified μ G b H t ω = 0} = 0 := by
  have h := lampertiModified_standard_normal μ G b ν H R t
  have hM := congrArg (fun M : Measure ℝ ↦ M ({0} : Set ℝ)) h
  change (μ.map (lampertiModified μ G b H t)) ({0} : Set ℝ) = gaussianReal 0 1 ({0} : Set ℝ) at hM
  rw [Measure.map_apply (measurable_lampertiModified μ G b H t) (measurableSet_singleton 0)] at hM
  letI := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  simpa using hM

#print axioms latentState_product_head
#print axioms latentState_same_marginal
#print axioms lampertiModified_no_endpoint_atom

end PositiveHurstFBM
