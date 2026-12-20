import FBMBridgePath
import Mathlib.MeasureTheory.Measure.Prod

/-!
Strict positivity of the exact killed allowed endpoint measure, relative
to the unkilled allowed endpoint measure. Both measures retain every
whitened endpoint coordinate and the two observed endpoints. This is the
measure-level bridge conclusion of the polynomial perturbation proof;
equivalence to the stationary product and a Hilbert–Schmidt killed
operator are separate problems.
-/

noncomputable section
set_option maxHeartbeats 700000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def bridgeWindowEnds {s : ℝ} (z : BridgeWindowIndex s → ℝ) : BridgeEndpointIndex → ℝ :=
  fun e ↦ z (.inl e)

def bridgeWindowGood {s : ℝ} (C : Set (BridgeEndpointIndex → ℝ)) : Set (BridgeWindowIndex s → ℝ) :=
  {z | bridgeWindowEnds z ∈ C ∧ z (.inl (.inr false)) < 0 ∧ z (.inl (.inr true)) < 0}

def bridgeWindowWall (s : ℝ) : Set (BridgeWindowIndex s → ℝ) :=
  {z | z (.inl (.inr false)) ≤ 0 ∧ z (.inl (.inr true)) ≤ 0 ∧ ∀ q, z (.inr q) ≤ 0}

theorem measurable_bridgeWindowEnds {s : ℝ} :
    Measurable (bridgeWindowEnds (s := s)) :=
  measurable_pi_iff.mpr (fun _ ↦ measurable_pi_apply _)

theorem measurableSet_bridgeWindowGood {s : ℝ} {C : Set (BridgeEndpointIndex → ℝ)}
    (hC : MeasurableSet C) : MeasurableSet (bridgeWindowGood (s := s) C) :=
  (hC.preimage measurable_bridgeWindowEnds).inter
    ((measurableSet_lt (measurable_pi_apply _) measurable_const).inter
      (measurableSet_lt (measurable_pi_apply _) measurable_const))

theorem measurableSet_bridgeWindowWall (s : ℝ) : MeasurableSet (bridgeWindowWall s) := by
  have he : bridgeWindowWall s =
      {z | z (.inl (.inr false)) ≤ 0} ∩ {z | z (.inl (.inr true)) ≤ 0} ∩
        ⋂ q : {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) s}, {z | z (.inr q) ≤ 0} := by
    ext z
    simp only [bridgeWindowWall, mem_setOf_eq, mem_inter_iff, mem_iInter, and_assoc]
  rw [he]
  exact ((measurableSet_le (measurable_pi_apply _) measurable_const).inter
    (measurableSet_le (measurable_pi_apply _) measurable_const)).inter
    (MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply _) measurable_const)

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)

theorem bridgeWindowWall_base_iff_clock (H : PositiveHurst) (s : ℝ) (ω : Ω) :
    bridgeWindowBase μ G b H s ω ∈ bridgeWindowWall s ↔
      wallCheck 0 s 0 (fun t ↦ lampertiModified μ G b H t ω) := by
  constructor
  · rintro ⟨h0,h1,hq⟩
    exact ⟨h0,h1,fun q h ↦ hq ⟨q,h⟩⟩
  · rintro ⟨h0,h1,hq⟩
    exact ⟨h0,h1,fun q ↦ hq q q.2⟩

/-- The measurable wall event here is the actual continuous-time wall event
for almost every sample, not a finite mesh or an imposed discrete model. -/
theorem ae_bridgeWindowWall_base_iff_actual [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂μ, bridgeWindowBase μ G b H s ω ∈ bridgeWindowWall s ↔
      ∀ t ∈ Icc (0 : ℝ) s, lampertiModified μ G b H t ω ≤ 0 := by
  filter_upwards [ae_continuous_lampertiModified μ ν G b H R] with ω hω
  exact (bridgeWindowWall_base_iff_clock μ G b H s ω).trans (wallCheck_iff_all hs hω.continuousOn)

theorem bridge_killed_allowed_pos_iff [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {s : ℝ} (hs : 0 < s)
    {C : Set (BridgeEndpointIndex → ℝ)} (hC : MeasurableSet C) :
    0 < μ (bridgeWindowBase μ G b H s ⁻¹' (bridgeWindowGood C ∩ bridgeWindowWall s)) ↔
      0 < μ (bridgeWindowBase μ G b H s ⁻¹' bridgeWindowGood C) := by
  constructor
  · intro h
    exact h.trans_le (measure_mono (preimage_mono inter_subset_left))
  · intro h
    obtain ⟨a,ha,hend,hobs,_⟩ := endpoint_invisible_bridge_direction H hs
    let E : Set (BridgeWindowIndex s → ℝ) := bridgeWindowGood C ∩ bridgeWindowWall s
    let Q : Set (Ω × ℝ) := bridgeWindowShift μ G b H s a ⁻¹' E
    have hE : MeasurableSet E :=
      (measurableSet_bridgeWindowGood hC).inter (measurableSet_bridgeWindowWall s)
    have hQ : MeasurableSet Q := hE.preimage (measurable_bridgeWindowShift μ G b H s a)
    have hLaw := bridgeWindowShift_law μ ν G b H R hs ha hend hobs
    have hEq : (bridgeGaussianProduct μ) Q = μ (bridgeWindowBase μ G b H s ⁻¹' E) := by
      have hm := congrArg (fun m : Measure (BridgeWindowIndex s → ℝ) ↦ m E) hLaw
      change ((bridgeGaussianProduct μ).map (bridgeWindowShift μ G b H s a)) E =
        (μ.map (bridgeWindowBase μ G b H s)) E at hm
      rw [Measure.map_apply (measurable_bridgeWindowShift μ G b H s a) hE,
        Measure.map_apply (measurable_bridgeWindowBase μ G b H s) hE] at hm
      exact hm
    let γ := gaussianReal 0 1
    have hIncl : (bridgeWindowBase μ G b H s ⁻¹' bridgeWindowGood C) ≤ᵐ[μ]
        Function.support (fun ω ↦ γ (Prod.mk ω ⁻¹' Q)) := by
      filter_upwards [ae_continuous_bridgeResidualPath μ ν G b H R s a] with ω hω
      intro hω'
      have hg : bridgeWindowBase μ G b H s ω ∈ bridgeWindowGood C := hω'
      have h0 : lampertiModified μ G b H 0 ω < 0 := hg.2.1
      have h1 : lampertiModified μ G b H s ω < 0 := hg.2.2
      have hf0 : bridgeResidualPath μ G b H s a ω 0 < 0 := by
        simpa [bridgeResidualPath,bridgeBump] using h0
      have hf1 : bridgeResidualPath μ G b H s a ω s < 0 := by
        simpa [bridgeResidualPath,bridgeBump] using h1
      have hγ := bridge_conditional_survival_positive (norm_pos_iff.mpr ha) hω hf0 hf1
      change γ (Prod.mk ω ⁻¹' Q) ≠ 0
      apply ne_of_gt
      refine hγ.trans_le (measure_mono ?_)
      intro x hx
      change bridgeWindowShift μ G b H s a (ω,x) ∈ E
      change bridgeWindowShift μ G b H s a (ω,x) ∈ bridgeWindowGood C ∧
        bridgeWindowShift μ G b H s a (ω,x) ∈ bridgeWindowWall s
      exact ⟨hg, h0.le,h1.le,fun q ↦ hx (q.1 : ℝ) q.2⟩
    have hpos : 0 < (bridgeGaussianProduct μ) Q := by
      rw [bridgeGaussianProduct, Measure.prod_apply hQ]
      exact (lintegral_pos_iff_support (measurable_measure_prodMk_left hQ)).2
        (h.trans_le (measure_mono_ae hIncl))
    change 0 < μ (bridgeWindowBase μ G b H s ⁻¹' E)
    rw [← hEq]
    exact hpos

def bridgeEndpointAllowedMeasure (H : PositiveHurst) (s : ℝ) :
    Measure (BridgeEndpointIndex → ℝ) :=
  (μ.restrict (bridgeWindowBase μ G b H s ⁻¹' bridgeWindowGood univ)).map
    (bridgeWindowEnds ∘ bridgeWindowBase μ G b H s)

def bridgeEndpointKilledMeasure (H : PositiveHurst) (s : ℝ) :
    Measure (BridgeEndpointIndex → ℝ) :=
  (μ.restrict (bridgeWindowBase μ G b H s ⁻¹' (bridgeWindowGood univ ∩ bridgeWindowWall s))).map
    (bridgeWindowEnds ∘ bridgeWindowBase μ G b H s)

private theorem bridgeEndpointAllowed_apply (H : PositiveHurst) (s : ℝ)
    {C : Set (BridgeEndpointIndex → ℝ)} (hc : MeasurableSet C) :
    bridgeEndpointAllowedMeasure μ G b H s C =
      μ (bridgeWindowBase μ G b H s ⁻¹' bridgeWindowGood C) := by
  let F := bridgeWindowEnds ∘ bridgeWindowBase μ G b H s
  have hm : Measurable F :=
    measurable_bridgeWindowEnds.comp (measurable_bridgeWindowBase μ G b H s)
  change ((μ.restrict _).map F) C = _
  rw [Measure.map_apply hm hc, Measure.restrict_apply (hc.preimage hm)]
  congr 1
  ext ω
  simp [F, bridgeWindowGood, and_assoc]

private theorem bridgeEndpointKilled_apply (H : PositiveHurst) (s : ℝ)
    {C : Set (BridgeEndpointIndex → ℝ)} (hc : MeasurableSet C) :
    bridgeEndpointKilledMeasure μ G b H s C =
      μ (bridgeWindowBase μ G b H s ⁻¹' (bridgeWindowGood C ∩ bridgeWindowWall s)) := by
  let F := bridgeWindowEnds ∘ bridgeWindowBase μ G b H s
  have hm : Measurable F :=
    measurable_bridgeWindowEnds.comp (measurable_bridgeWindowBase μ G b H s)
  change ((μ.restrict _).map F) C = _
  rw [Measure.map_apply hm hc, Measure.restrict_apply (hc.preimage hm)]
  congr 1
  ext ω
  simp [F, bridgeWindowGood, and_assoc]

/-- The exact killed endpoint law is equivalent to the true unkilled
endpoint law restricted to negative observation at both ends. Equivalence
to a reference product measure and its L² Radon–Nikodym derivative do not
follow from this theorem alone. -/
theorem bridge_killed_endpoint_mutual_ac [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {s : ℝ} (hs : 0 < s) :
    (bridgeEndpointKilledMeasure μ G b H s ≪ bridgeEndpointAllowedMeasure μ G b H s) ∧
      (bridgeEndpointAllowedMeasure μ G b H s ≪ bridgeEndpointKilledMeasure μ G b H s) := by
  have hP (C : Set (BridgeEndpointIndex → ℝ)) (hC : MeasurableSet C) :
      (0 < bridgeEndpointKilledMeasure μ G b H s C) ↔
        (0 < bridgeEndpointAllowedMeasure μ G b H s C) := by
    rw [bridgeEndpointKilled_apply μ G b H s hC, bridgeEndpointAllowed_apply μ G b H s hC]
    exact bridge_killed_allowed_pos_iff μ ν G b H R hs hC
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun C hC h0 ↦ ?_
    by_contra hk
    exact (ne_of_gt ((hP C hC).mp (pos_iff_ne_zero.mpr hk))) h0
  · refine Measure.AbsolutelyContinuous.mk fun C hC h0 ↦ ?_
    by_contra ha
    exact (ne_of_gt ((hP C hC).mpr (pos_iff_ne_zero.mpr ha))) h0

#print axioms ae_bridgeWindowWall_base_iff_actual
#print axioms bridge_killed_allowed_pos_iff
#print axioms bridge_killed_endpoint_mutual_ac

end PositiveHurstFBM
