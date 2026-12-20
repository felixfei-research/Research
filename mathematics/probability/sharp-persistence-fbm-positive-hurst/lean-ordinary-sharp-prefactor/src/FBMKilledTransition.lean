import FBMMarkovPathSkeleton
import FBMKilledOperator

/-!
Literal cut identity for the continuous-time wall. The fixed rational
readback clocks are local to each translated window, including the cut
itself; a zero atom at the deterministic cut cannot be silently discarded.
No conditional law or operator semigroup is asserted here.
-/

noncomputable section
set_option maxHeartbeats 750000
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

abbrev WallLocalRat (s : ℝ) := {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) s}

def shiftedActualAlive (H : PositiveHurst) (r s : ℝ) : Set Ω :=
  {ω | lampertiModified μ G b H r ω < 0 ∧ lampertiModified μ G b H (r+s) ω < 0 ∧
    ∀ q : WallLocalRat s, lampertiModified μ G b H (r+(q.1 : ℝ)) ω ≤ 0}

theorem measurable_shiftedActualAlive (H : PositiveHurst) (r s : ℝ) :
    MeasurableSet (shiftedActualAlive μ G b H r s) := by
  have he : shiftedActualAlive μ G b H r s =
      {ω | lampertiModified μ G b H r ω < 0} ∩ {ω | lampertiModified μ G b H (r+s) ω < 0} ∩
        ⋂ q : WallLocalRat s, {ω | lampertiModified μ G b H (r+(q.1 : ℝ)) ω ≤ 0} := by
    ext ω
    simp only [shiftedActualAlive,mem_setOf_eq,mem_inter_iff,mem_iInter,and_assoc]
  rw [he]
  exact ((measurableSet_lt (measurable_lampertiModified μ G b H r) measurable_const).inter
    (measurableSet_lt (measurable_lampertiModified μ G b H (r+s)) measurable_const)).inter
    (MeasurableSet.iInter fun q ↦ measurableSet_le
      (measurable_lampertiModified μ G b H (r+(q.1 : ℝ))) measurable_const)

theorem ae_shiftedActualAlive_continuous (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν)
    (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂μ, ω ∈ shiftedActualAlive μ G b H r s ↔
      (lampertiModified μ G b H r ω < 0 ∧ lampertiModified μ G b H (r+s) ω < 0) ∧
        ∀ u ∈ Icc (0 : ℝ) s, lampertiModified μ G b H (r+u) ω ≤ 0 := by
  filter_upwards [ae_continuous_lampertiModified μ ν G b H R] with ω hω
  let f (u : ℝ) := lampertiModified μ G b H (r+u) ω
  have hf : Continuous f := hω.comp (continuous_const.add continuous_id)
  change (lampertiModified μ G b H r ω < 0 ∧ lampertiModified μ G b H (r+s) ω < 0 ∧
    ∀ q : WallLocalRat s, f q ≤ 0) ↔ _ 
  constructor
  · rintro ⟨hA,hB,hq⟩
    have hC : wallCheck 0 s 0 f := by
      refine ⟨?_,hB.le,fun q h ↦ hq ⟨q,h⟩⟩
      simpa [f] using hA.le
    exact ⟨⟨hA,hB⟩,(wallCheck_iff_all hs hf.continuousOn).1 hC⟩
  · rintro ⟨⟨hA,hB⟩,hf⟩
    exact ⟨hA,hB,fun q ↦ hf q q.2⟩

theorem ae_killedWindow_cut_composes (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (killedOnPath μ G b H (s+t) : Set Ω) =ᵐ[μ]
      (killedOnPath μ G b H s ∩ shiftedActualAlive μ G b H s t : Set Ω) := by
  have hNe : ∀ᵐ ω ∂μ, lampertiModified μ G b H s ω ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using lampertiModified_no_endpoint_atom μ G b ν H R s
  filter_upwards [ae_killedOnPath_actual μ G b ν H R (add_nonneg hs ht),
    ae_killedOnPath_actual μ G b ν H R hs,ae_shiftedActualAlive_continuous μ ν G b H R s ht,hNe]
    with ω hAll hL hR hNeω
  apply propext
  change ω ∈ killedOnPath μ G b H (s+t) ↔
    ω ∈ killedOnPath μ G b H s ∧ ω ∈ shiftedActualAlive μ G b H s t
  rw [hAll,hL,hR]
  constructor
  · rintro ⟨⟨h0,hFin⟩,hWall⟩
    have hS : lampertiModified μ G b H s ω < 0 :=
      lt_of_le_of_ne (hWall s ⟨hs,le_add_of_nonneg_right ht⟩) hNeω
    refine ⟨⟨⟨h0,hS⟩,fun u h ↦ hWall u ⟨h.1,h.2.trans (le_add_of_nonneg_right ht)⟩⟩,
      ⟨⟨hS,hFin⟩,?_⟩⟩
    exact fun u h ↦ hWall (s+u) ⟨add_nonneg hs h.1,add_le_add_left h.2 s⟩
  · rintro ⟨⟨⟨h0,_⟩,hWL⟩,⟨⟨_,hFin⟩,hWR⟩⟩
    refine ⟨⟨h0,hFin⟩,?_⟩
    intro u hu
    by_cases h : u ≤ s
    · exact hWL u ⟨hu.1,h⟩
    · have h' : u-s ∈ Icc (0 : ℝ) t := ⟨sub_nonneg.2 (not_le.1 h).le,by linarith [hu.2]⟩
      have he := hWR (u-s) h'
      convert he using 1 <;> ring

abbrev TrueWallClock (s : ℝ) := Bool ⊕ WallLocalRat s

def trueWallClockTime (s : ℝ) : TrueWallClock s → ℝ
  | .inl e => if e then s else 0
  | .inr q => (q.1 : ℝ)

theorem trueWallClockTime_nonneg {s : ℝ} (hs : 0 ≤ s) (q : TrueWallClock s) :
    0 ≤ trueWallClockTime s q := by
  rcases q with e|q
  · cases e <;> simp [trueWallClockTime,hs]
  · exact q.property.1

def wallTerminalState {s : ℝ} (z : MarkovFutureIndex (TrueWallClock s) → ℝ) : State :=
  unpackLatentState (fun i ↦ z (.inl true,some i))

theorem measurable_wallTerminalState (s : ℝ) :
    Measurable (wallTerminalState (s := s)) :=
  measurable_unpackLatentState.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

def wallFutureTest {s : ℝ} (B : Set State) : Set (MarkovFutureIndex (TrueWallClock s) → ℝ) :=
  {z | z (.inl false,none) < 0 ∧ z (.inl true,none) < 0 ∧
    (∀ q : WallLocalRat s,z (.inr q,none) ≤ 0) ∧ wallTerminalState z ∈ B}

theorem measurableSet_wallFutureTest {s : ℝ} {B : Set State} (hB : MeasurableSet B) :
    MeasurableSet (wallFutureTest (s := s) B) := by
  have he : wallFutureTest (s := s) B =
      {z | z (.inl false,none) < 0} ∩ {z | z (.inl true,none) < 0} ∩
        ((⋂ q : WallLocalRat s,{z | z (.inr q,none) ≤ 0}) ∩ wallTerminalState ⁻¹' B) := by
    ext z
    simp only [wallFutureTest,mem_setOf_eq,mem_inter_iff,mem_iInter,Set.mem_preimage,and_assoc]
  rw [he]
  exact ((measurableSet_lt (measurable_pi_apply _) measurable_const).inter
    (measurableSet_lt (measurable_pi_apply _) measurable_const)).inter
    ((MeasurableSet.iInter fun q ↦ measurableSet_le (measurable_pi_apply _) measurable_const).inter
      (hB.preimage (measurable_wallTerminalState s)))

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem ae_wallFutureTest_actual (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν)
    (r s : ℝ) (B : Set State) :
    ∀ᵐ ω ∂μ,
      trueMarkovFuture μ G b H r (trueWallClockTime s) ω ∈ wallFutureTest B ↔
      ω ∈ shiftedActualAlive μ G b H r s ∧ latentStateSample μ G b H (r+s) ω ∈ B := by
  filter_upwards [ae_trueMarkovFuture_continuous_observations μ G b ν H R r (trueWallClockTime s)]
    with ω h
  have hState :
      wallTerminalState (trueMarkovFuture μ G b H r (trueWallClockTime s) ω) =
        latentStateSample μ G b H (r+s) ω := by
    unfold wallTerminalState latentStateSample
    congr 1
    funext i
    exact trueMarkovFuture_state_coord μ G b H r (trueWallClockTime s) ω (.inl true) i
  simp only [wallFutureTest,mem_setOf_eq]
  rw [hState,h (.inl false),h (.inl true)]
  have hQ (q : WallLocalRat s) :
      trueMarkovFuture μ G b H r (trueWallClockTime s) ω (.inr q,none) =
        lampertiModified μ G b H (r+(q.1 : ℝ)) ω := h (.inr q)
  simp only [trueWallClockTime,Bool.false_eq_true,if_false,if_true,add_zero,hQ,
    shiftedActualAlive,mem_setOf_eq,and_assoc]

/-- For every earlier-clock event A, the true killed terminal probability
is the integral of a time-homogeneous state function over A. The same
state function is used at every deterministic cut, including cut zero. -/
theorem actual_killed_transition_probability_product {J : Type*} [Countable J]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {s : ℝ} (hs : 0 ≤ s)
    {B : Set State} (hB : MeasurableSet B) :
    ∃ p : LatentSampleSpace → ℝ≥0∞, Measurable p ∧ (∀ y, p y ≤ 1) ∧
      ∀ t (r : J → ℝ), (∀ j, r j ≤ t) →
      ∀ A : Set (MarkovPastIndex J → ℝ), MeasurableSet A →
      μ ((trueMarkovPast μ G b H t r ⁻¹' A) ∩
        (shiftedActualAlive μ G b H t s ∩ latentStateSample μ G b H (t+s) ⁻¹' B)) =
        ∫⁻ ω in trueMarkovPast μ G b H t r ⁻¹' A,
          p (sampledLatentCoordinates μ G b H t ω) ∂μ := by
  let u := trueWallClockTime s
  let E := μ.map (trueMarkovFutureInnovation μ G b H 0 u)
  letI : IsProbabilityMeasure E := Measure.isProbabilityMeasure_map
    (measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _).aemeasurable
  obtain ⟨W,hW,hMarkov⟩ := actual_markov_skeleton_homogeneous_product (J := J) μ G b H u
    (trueWallClockTime_nonneg hs)
  let F (yz : LatentSampleSpace × (MarkovFutureIndex (TrueWallClock s) → ℝ)) :=
    fun p ↦ W p yz.1 + yz.2 p
  have hF : Measurable F := measurable_pi_iff.mpr fun p ↦
    ((hW p).comp measurable_fst).add ((measurable_pi_apply p).comp measurable_snd)
  let S := F ⁻¹' wallFutureTest B
  have hS : MeasurableSet S := (measurableSet_wallFutureTest hB).preimage hF
  let p (y : LatentSampleSpace) := E (Prod.mk y ⁻¹' S)
  have hp : Measurable p := measurable_measure_prodMk_left hS
  have hBound (y : LatentSampleSpace) : p y ≤ 1 := by
    have he := measure_mono (μ := E) (subset_univ (Prod.mk y ⁻¹' S))
    simpa only [p,measure_univ] using he
  refine ⟨p,hp,hBound,?_⟩
  intro t r hr A hA
  let L := trueMarkovPast μ G b H t r
  let V := trueMarkovFuture μ G b H t u
  let Z := trueMarkovMeanAdd (J := J) W
  let m := μ.map L
  let read (x : MarkovPastIndex J → ℝ) (i : LatentCoordinate) := x (.inl (),i)
  have hmL : Measurable L := measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _
  have hmV : Measurable V := measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _
  have hRead : Measurable read := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hLaw : μ.map (fun ω ↦ (L ω,V ω)) = (m.prod E).map Z := hMarkov t r hr
  have hBtest : MeasurableSet (wallFutureTest (s := s) B) := measurableSet_wallFutureTest hB
  have hOne : ((L ⁻¹' A) ∩ (shiftedActualAlive μ G b H t s ∩ latentStateSample μ G b H (t+s) ⁻¹' B) : Set Ω) =ᵐ[μ]
      ((fun ω ↦ (L ω,V ω)) ⁻¹' (A ×ˢ wallFutureTest B) : Set Ω) := by
    filter_upwards [ae_wallFutureTest_actual μ ν G b H R t s B] with ω h
    apply propext
    change (L ω ∈ A ∧ ω ∈ shiftedActualAlive μ G b H t s ∧ latentStateSample μ G b H (t+s) ω ∈ B) ↔
      (L ω ∈ A ∧ V ω ∈ wallFutureTest B)
    exact and_congr_right (fun _ ↦ h.symm)
  rw [measure_congr hOne,← Measure.map_apply (hmL.prodMk hmV) (hA.prod hBtest),hLaw,
    Measure.map_apply (measurable_trueMarkovMeanAdd hW) (hA.prod hBtest)]
  rw [Measure.prod_apply ((hA.prod hBtest).preimage (measurable_trueMarkovMeanAdd hW))]
  have hPoint (x : MarkovPastIndex J → ℝ) :
      E (Prod.mk x ⁻¹' (Z ⁻¹' (A ×ˢ wallFutureTest B))) =
        A.indicator (p ∘ read) x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      congr 1
      ext z
      simp only [Set.mem_preimage,Set.mem_prod,hx,true_and,Z,trueMarkovMeanAdd,p,read,S,F,
        Function.comp_apply]
    · rw [Set.indicator_of_notMem hx]
      have hEmpty : Prod.mk x ⁻¹' (Z ⁻¹' (A ×ˢ wallFutureTest B)) = ∅ := by
        ext z
        simp [Z,trueMarkovMeanAdd,hx]
      rw [hEmpty,measure_empty]
  calc
    _ = ∫⁻ x, A.indicator (p ∘ read) x ∂m := lintegral_congr hPoint
    _ = _ := by
      rw [lintegral_indicator hA]
      change (∫⁻ x in A, (p ∘ read) x ∂μ.map L) =
        ∫⁻ ω in L ⁻¹' A, p (sampledLatentCoordinates μ G b H t ω) ∂μ
      rw [Measure.restrict_map hmL hA,lintegral_map (hp.comp hRead) hmL] <;> rfl

#print axioms ae_wallFutureTest_actual
#print axioms actual_killed_transition_probability_product


#print axioms ae_shiftedActualAlive_continuous
#print axioms ae_killedWindow_cut_composes

end PositiveHurstFBM

