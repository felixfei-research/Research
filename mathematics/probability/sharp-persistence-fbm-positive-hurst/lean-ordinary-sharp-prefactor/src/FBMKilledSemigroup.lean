import FBMKilledKernelReadback

/-!
The exact continuous-time killed semigroup in the original
ordinary positive-Hurst fBM lift. This composes the verified homogeneous
chronological Markov law, the literal two-window survival cut, and the
verified L² representation. No compactness, spectrum or persistence
asymptotic is inferred from this identity.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def windowPastState {s : ℝ} (x : MarkovPastIndex (TrueWallClock s) → ℝ) (q : TrueWallClock s) :
    LatentSampleSpace :=
  fun j ↦ x (.inr q,j)

def allowedPastTest {s : ℝ} (O : LatentSampleSpace → ℝ) (A : Set State) :
    Set (MarkovPastIndex (TrueWallClock s) → ℝ) :=
  {x | unpackLatentState (windowPastState x (.inl false)) ∈ A ∧
    O (windowPastState x (.inl false)) < 0 ∧ O (windowPastState x (.inl true)) < 0 ∧
    ∀ q : WallLocalRat s, O (windowPastState x (.inr q)) ≤ 0}

theorem measurable_windowPastState {s : ℝ} (q : TrueWallClock s) :
    Measurable (fun x ↦ windowPastState x q) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

theorem measurableSet_allowedPastTest {s : ℝ} {O : LatentSampleSpace → ℝ}
    (hO : Measurable O) {A : Set State} (hA : MeasurableSet A) :
    MeasurableSet (allowedPastTest (s := s) O A) := by
  have he : allowedPastTest (s := s) O A =
    (fun x ↦ unpackLatentState (windowPastState x (.inl false))) ⁻¹' A ∩
      ({x | O (windowPastState x (.inl false)) < 0} ∩
        ({x | O (windowPastState x (.inl true)) < 0} ∩
          ⋂ q : WallLocalRat s,{x | O (windowPastState x (.inr q)) ≤ 0})) := by
    ext x
    simp only [allowedPastTest,mem_setOf_eq,Set.mem_preimage,mem_inter_iff,mem_iInter]
  rw [he]
  exact (hA.preimage (measurable_unpackLatentState.comp (measurable_windowPastState (.inl false)))).inter
    ((measurableSet_lt (hO.comp (measurable_windowPastState (.inl false))) measurable_const).inter
    ((measurableSet_lt (hO.comp (measurable_windowPastState (.inl true))) measurable_const).inter
    (MeasurableSet.iInter fun _ ↦ measurableSet_le (hO.comp (measurable_windowPastState _)) measurable_const)))

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem ae_allowedPastTest_actual (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν)
    {s : ℝ} (hs : 0 ≤ s) {O : LatentSampleSpace → ℝ}
    (hObs : ∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t)
    (A : Set State) :
    (trueMarkovPast μ G b H s (trueWallClockTime s) ⁻¹' allowedPastTest O A : Set Ω) =ᵐ[μ]
      ((latentStateSample μ G b H 0 ⁻¹' A) ∩ killedOnPath μ G b H s : Set Ω) := by
  have h (q : TrueWallClock s) :
      (fun ω ↦ O (windowPastState (trueMarkovPast μ G b H s (trueWallClockTime s) ω) q)) =ᵐ[μ]
        lampertiModified μ G b H (trueWallClockTime s q) := (hObs _).symm
  filter_upwards [ae_all_iff.mpr h,ae_shiftedAlive_at_zero μ ν G b H R hs] with ω hω hC
  apply propext
  change _ ↔ latentStateSample μ G b H 0 ω ∈ A ∧ ω ∈ killedOnPath μ G b H s
  have hCS : ω ∈ shiftedActualAlive μ G b H 0 s ↔ ω ∈ killedOnPath μ G b H s := Iff.of_eq hC
  refine Iff.trans ?_ (and_congr_right (fun _ ↦ hCS))
  have hQ (q : WallLocalRat s) :
      O (windowPastState (trueMarkovPast μ G b H s (trueWallClockTime s) ω) (.inr q)) =
        lampertiModified μ G b H (q.1 : ℝ) ω := hω (.inr q)
  have h0 :
      O (windowPastState (trueMarkovPast μ G b H s (trueWallClockTime s) ω) (.inl false)) =
        lampertiModified μ G b H 0 ω := hω (.inl false)
  have hs0 :
      O (windowPastState (trueMarkovPast μ G b H s (trueWallClockTime s) ω) (.inl true)) =
        lampertiModified μ G b H s ω := hω (.inl true)
  let z := trueMarkovPast μ G b H s (trueWallClockTime s) ω
  have hY : unpackLatentState (windowPastState z (.inl false)) =
      latentStateSample μ G b H 0 ω := rfl
  change
    (unpackLatentState (windowPastState z (.inl false)) ∈ A ∧
      O (windowPastState z (.inl false)) < 0 ∧ O (windowPastState z (.inl true)) < 0 ∧
      ∀ q : WallLocalRat s, O (windowPastState z (.inr q)) ≤ 0) ↔
    (latentStateSample μ G b H 0 ω ∈ A ∧
      lampertiModified μ G b H 0 ω < 0 ∧ lampertiModified μ G b H (0+s) ω < 0 ∧
      ∀ q : WallLocalRat s, lampertiModified μ G b H (0+(q.1 : ℝ)) ω ≤ 0)
  have h0' : O (windowPastState z (.inl false)) = lampertiModified μ G b H 0 ω := h0
  have hs0' : O (windowPastState z (.inl true)) = lampertiModified μ G b H s ω := hs0
  have hQ' (q : WallLocalRat s) : O (windowPastState z (.inr q)) =
      lampertiModified μ G b H (q.1 : ℝ) ω := hQ q
  simp only [hY,h0',hs0',hQ',zero_add]

private theorem killedStatePair_rectangle_path (H : PositiveHurst) (s : ℝ)
    {A B : Set State} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    exactKilledStatePair μ G b H s (A ×ˢ B) =
      μ ((latentStateSample μ G b H 0 ⁻¹' A) ∩ (killedOnPath μ G b H s ∩
        latentStateSample μ G b H s ⁻¹' B)) := by
  rw [exactKilledStatePair,Measure.map_apply (measurable_exactStatePairSample μ G b H s) (hA.prod hB),
    Measure.restrict_apply ((hA.prod hB).preimage (measurable_exactStatePairSample μ G b H s))]
  congr 1
  ext ω
  change ((latentStateSample μ G b H 0 ω ∈ A ∧ latentStateSample μ G b H s ω ∈ B) ∧
      ω ∈ killedOnPath μ G b H s) ↔
    (latentStateSample μ G b H 0 ω ∈ A ∧ ω ∈ killedOnPath μ G b H s ∧
      latentStateSample μ G b H s ω ∈ B)
  tauto

theorem actualKilledL2_indicator_semigroup_pairing (H : PositiveHurst)
    (R : ContinuousOrdinaryFBM H ν) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {A B : Set State} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    letI : IsProbabilityMeasure (stationaryEndpointLaw μ G b H) :=
      Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
    ⟪stateIndicatorL2 hA,actualKilledL2 μ G b H (s+t) (stateIndicatorL2 hB)⟫_ℝ =
      ⟪stateIndicatorL2 hA,actualKilledL2 μ G b H s
        (actualKilledL2 μ G b H t (stateIndicatorL2 hB))⟫_ℝ := by
  let m := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure m :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  let a : Lp ℝ 2 m := stateIndicatorL2 hA
  let d : Lp ℝ 2 m := stateIndicatorL2 hB
  obtain ⟨O,hO,hObs⟩ := actual_Lamperti_is_fixed_Borel_state_observation μ G b ν H R
  obtain ⟨p,hp,hpB,hWitness,hKp⟩ :=
    actualKilledL2_terminal_indicator_readback (J := TrueWallClock s) μ ν G b H R ht hB
  let r := trueWallClockTime s
  let P := trueMarkovPast μ G b H s r
  let C := killedOnPath μ G b H s
  let A₀ := latentStateSample μ G b H 0 ⁻¹' A
  let S := P ⁻¹' allowedPastTest O A
  have hS : (S : Set Ω) =ᵐ[μ] (A₀ ∩ C : Set Ω) := ae_allowedPastTest_actual μ ν G b H R hs hObs A
  have hr (q : TrueWallClock s) : r q ≤ s := by
    rcases q with e|q
    · cases e <;> simp [r,trueWallClockTime,hs]
    · exact q.property.2
  have hProb := hWitness s r hr (allowedPastTest (s := s) O A) (measurableSet_allowedPastTest hO hA)
  let Q (ω : Ω) := p (sampledLatentCoordinates μ G b H s ω)
  change μ (S ∩ (shiftedActualAlive μ G b H s t ∩ latentStateSample μ G b H (s+t) ⁻¹' B)) =
    ∫⁻ ω in S, Q ω ∂μ at hProb
  have hMeasure :
      exactKilledStatePair μ G b H (s+t) (A ×ˢ B) = ∫⁻ ω in S, Q ω ∂μ := by
    rw [killedStatePair_rectangle_path μ G b H (s+t) hA hB,← hProb]
    apply measure_congr
    filter_upwards [hS,ae_killedWindow_cut_composes μ ν G b H R hs ht] with ω hSω hCω
    apply propext
    change (ω ∈ A₀ ∧ ω ∈ killedOnPath μ G b H (s+t) ∧ latentStateSample μ G b H (s+t) ω ∈ B) ↔
      (ω ∈ S ∧ ω ∈ shiftedActualAlive μ G b H s t ∧ latentStateSample μ G b H (s+t) ω ∈ B)
    have hS' : ω ∈ S ↔ ω ∈ A₀ ∧ ω ∈ C := Iff.of_eq hSω
    have hC' : ω ∈ killedOnPath μ G b H (s+t) ↔ ω ∈ C ∧ ω ∈ shiftedActualAlive μ G b H s t := Iff.of_eq hCω
    rw [hS',hC']
    tauto
  have hA₀ : MeasurableSet A₀ := hA.preimage (measurable_latentStateSample μ G b H 0)
  have hQm : Measurable Q := hp.comp (measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _)
  have hQtop (ω : Ω) : Q ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpB _)
  have hQint : Integrable (fun ω ↦ (Q ω).toReal) (μ.restrict S) := by
    let hL : MemLp (fun ω ↦ (Q ω).toReal) 2 (μ.restrict S) :=
      MemLp.of_bound hQm.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hpB (sampledLatentCoordinates μ G b H s ω)))
    exact hL.integrable (by norm_num)
  have hLin : (∫⁻ ω in S, Q ω ∂μ).toReal = ∫ ω in S, (Q ω).toReal ∂μ := by
    have hQ₀ : 0 ≤ᵐ[μ.restrict S] fun ω ↦ (Q ω).toReal := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
    have ht₀ := ofReal_integral_eq_lintegral_ofReal hQint hQ₀
    have he : (∫⁻ ω in S, ENNReal.ofReal (Q ω).toReal ∂μ) = ∫⁻ ω in S, Q ω ∂μ :=
      lintegral_congr (fun ω ↦ ENNReal.ofReal_toReal (hQtop ω))
    rw [he] at ht₀
    exact (congrArg ENNReal.toReal ht₀).symm.trans
      (ENNReal.toReal_ofReal (integral_nonneg_of_ae hQ₀))
  have hAae := (endpointSample_measurePreserving μ G b H 0).quasiMeasurePreserving.ae_eq_comp
    (show (a : State → ℝ) =ᵐ[m] A.indicator (fun _ ↦ 1) from indicatorConstLp_coeFn)
  have hKae := (endpointSample_measurePreserving μ G b H s).quasiMeasurePreserving.ae_eq_comp hKp
  have hConv :
      (∫ ω in C, a (latentStateSample μ G b H 0 ω) *
        (actualKilledL2 μ G b H t d) (latentStateSample μ G b H s ω) ∂μ) =
      ∫ ω in S, (Q ω).toReal ∂μ := by
    rw [Measure.restrict_congr_set hS,← Measure.restrict_restrict hA₀,← integral_indicator hA₀]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := C) hAae,ae_restrict_of_ae (s := C) hKae] with ω ha hk
    change a (latentStateSample μ G b H 0 ω) =
      A.indicator (fun _ ↦ 1) (latentStateSample μ G b H 0 ω) at ha
    change (actualKilledL2 μ G b H t d) (latentStateSample μ G b H s ω) =
      (p (packOrdinaryState (latentStateSample μ G b H s ω))).toReal at hk
    rw [ha,hk,pack_actualState]
    by_cases h : ω ∈ A₀
    · have h' : latentStateSample μ G b H 0 ω ∈ A := h
      rw [Set.indicator_of_mem h,Set.indicator_of_mem h',one_mul]
    · have h' : latentStateSample μ G b H 0 ω ∉ A := h
      rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h',zero_mul]
  change ⟪a,actualKilledL2 μ G b H (s+t) d⟫_ℝ =
    ⟪a,actualKilledL2 μ G b H s (actualKilledL2 μ G b H t d)⟫_ℝ
  have hRect := actualKilledL2_rectangle μ G b H (s+t) hA hB
  change ⟪a,actualKilledL2 μ G b H (s+t) d⟫_ℝ =
    (exactKilledStatePair μ G b H (s+t) (A ×ˢ B)).toReal at hRect
  rw [hRect,hMeasure,hLin,actualKilledL2_expectation]
  exact hConv.symm

theorem actualKilledL2_semigroup (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    actualKilledL2 μ G b H (s+t) = (actualKilledL2 μ G b H s).comp (actualKilledL2 μ G b H t) := by
  let m := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure m :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  let P := actualKilledL2 μ G b H (s+t)
  let Q := (actualKilledL2 μ G b H s).comp (actualKilledL2 μ G b H t)
  have hIndicator {B : Set State} (hB : MeasurableSet B) :
      P (stateIndicatorL2 hB) = Q (stateIndicatorL2 hB) := by
    apply Lp.ext
    refine Lp.ae_eq_of_forall_setIntegral_eq _ _ (by norm_num) (by norm_num)
      (fun _ _ _ ↦ ((Lp.memLp _).integrable (by norm_num)).integrableOn)
      (fun _ _ _ ↦ ((Lp.memLp _).integrable (by norm_num)).integrableOn) ?_
    intro A hA _
    rw [← stateIndicatorL2_inner hA (P (stateIndicatorL2 hB)),
        ← stateIndicatorL2_inner hA (Q (stateIndicatorL2 hB))]
    exact actualKilledL2_indicator_semigroup_pairing μ ν G b H R hs ht hA hB
  apply ContinuousLinearMap.ext
  intro g
  refine Lp.induction (p := 2) (μ := m) (by norm_num) (fun g ↦ P g = Q g) (fun c B hB hμB ↦ ?_)
    (fun f g hf hg _ h₁ h₂ ↦ by simp only [map_add,h₁,h₂])
    (isClosed_eq P.continuous Q.continuous) g
  rw [Lp.simpleFunc.coe_indicatorConst]
  have he : (indicatorConstLp 2 hB hμB.ne c : Lp ℝ 2 m) = c • stateIndicatorL2 hB := by
    apply Lp.ext
    have h₀ : ((indicatorConstLp 2 hB hμB.ne c : Lp ℝ 2 m) : State → ℝ) =ᵐ[m] B.indicator (fun _ ↦ c) :=
      indicatorConstLp_coeFn
    have h₁ : ((stateIndicatorL2 hB : Lp ℝ 2 m) : State → ℝ) =ᵐ[m] B.indicator (fun _ ↦ 1) :=
      indicatorConstLp_coeFn
    filter_upwards [h₀,h₁,Lp.coeFn_smul c (stateIndicatorL2 hB : Lp ℝ 2 m)] with y h₀ h₁ h₂
    simp only [Pi.smul_apply,smul_eq_mul] at h₂
    rw [h₀,h₂,h₁]
    by_cases h : y ∈ B <;> simp [h]
  change P (indicatorConstLp 2 hB hμB.ne c) = Q (indicatorConstLp 2 hB hμB.ne c)
  rw [he,map_smul,map_smul,hIndicator hB]

#print axioms actualKilledL2_indicator_semigroup_pairing
#print axioms actualKilledL2_semigroup

end PositiveHurstFBM
