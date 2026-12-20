import FBMKilledTransition
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
At deterministic time zero the true conditional killed probability
constructed from the independent innovations agrees a.e. with the
actual contracted L² operator on a terminal indicator. This is a
readback theorem for the literal killed Gaussian lift, and is used for
the composition at a later deterministic cut.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def packOrdinaryState (y : State) : LatentSampleSpace
  | .inl i => slowNormal y i
  | .inr k => fastNormal y k.1 k.2

theorem measurable_packOrdinaryState : Measurable packOrdinaryState := by
  apply measurable_pi_iff.mpr
  intro i
  rcases i with i|k
  · cases i <;> simp only [packOrdinaryState,slowNormal,Bool.false_eq_true,if_false,if_true]
    exacts [measurable_fst.comp measurable_snd,measurable_fst]
  · exact (measurable_pi_apply k.2).comp (measurable_fastNormal k.1)

theorem pack_unpackOrdinaryState (x : LatentSampleSpace) :
    packOrdinaryState (unpackLatentState x) = x := by
  funext i
  rcases i with i|⟨i,n⟩
  · cases i <;> rfl
  · rfl

def stateIndicatorL2 {m : Measure State} [IsFiniteMeasure m] {A : Set State} (hA : MeasurableSet A) :
    Lp ℝ 2 m :=
  indicatorConstLp 2 hA (measure_ne_top m A) 1

theorem stateIndicatorL2_inner {m : Measure State} [IsFiniteMeasure m]
    {A : Set State} (hA : MeasurableSet A) (g : Lp ℝ 2 m) :
    ⟪stateIndicatorL2 hA,g⟫_ℝ = ∫ y in A, g y ∂m := by
  rw [L2.inner_def,← integral_indicator hA]
  apply integral_congr_ae
  have h : ((stateIndicatorL2 hA : Lp ℝ 2 m) : State → ℝ) =ᵐ[m] A.indicator (fun _ ↦ 1) :=
    indicatorConstLp_coeFn
  filter_upwards [h] with y hy
  rw [hy]
  by_cases hh : y ∈ A <;> simp [hh]

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem pack_actualState (H : PositiveHurst) (t : ℝ) (ω : Ω) :
    packOrdinaryState (latentStateSample μ G b H t ω) = sampledLatentCoordinates μ G b H t ω :=
  pack_unpackOrdinaryState _

theorem ae_shiftedAlive_at_zero (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν)
    {s : ℝ} (hs : 0 ≤ s) :
    (shiftedActualAlive μ G b H 0 s : Set Ω) =ᵐ[μ] (killedOnPath μ G b H s : Set Ω) := by
  filter_upwards [ae_shiftedActualAlive_continuous μ ν G b H R 0 hs,
    ae_killedOnPath_actual μ G b ν H R hs] with ω hShift h
  apply propext
  change ω ∈ shiftedActualAlive μ G b H 0 s ↔ ω ∈ killedOnPath μ G b H s
  rw [hShift,h]
  simp

def TrueKilledConditionalWitness {J : Type*} (H : PositiveHurst) (s : ℝ) (B : Set State)
    (p : LatentSampleSpace → ℝ≥0∞) : Prop :=
  ∀ t (r : J → ℝ), (∀ j, r j ≤ t) →
  ∀ A : Set (MarkovPastIndex J → ℝ), MeasurableSet A →
    μ ((trueMarkovPast μ G b H t r ⁻¹' A) ∩
      (shiftedActualAlive μ G b H t s ∩ latentStateSample μ G b H (t+s) ⁻¹' B)) =
      ∫⁻ ω in trueMarkovPast μ G b H t r ⁻¹' A,
        p (sampledLatentCoordinates μ G b H t ω) ∂μ

theorem actualKilledL2_terminal_indicator_readback {J : Type*} [Countable J]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {s : ℝ}
    (hs : 0 ≤ s) {B : Set State} (hB : MeasurableSet B) :
    letI : IsProbabilityMeasure (stationaryEndpointLaw μ G b H) :=
      Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
    ∃ p : LatentSampleSpace → ℝ≥0∞, Measurable p ∧ (∀ y, p y ≤ 1) ∧
      TrueKilledConditionalWitness (J := J) μ G b H s B p ∧
      (actualKilledL2 μ G b H s (stateIndicatorL2 hB) : State → ℝ) =ᵐ[stationaryEndpointLaw μ G b H]
        (fun y ↦ (p (packOrdinaryState y)).toReal) := by
  let m := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure m :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  let bB : Lp ℝ 2 m := stateIndicatorL2 hB
  let K := actualKilledL2 μ G b H s
  obtain ⟨p,hp,hBound,hWitness⟩ :=
    actual_killed_transition_probability_product (J := J) μ ν G b H R hs hB
  refine ⟨p,hp,hBound,hWitness,?_⟩
  let g (y : State) : ℝ := (p (packOrdinaryState y)).toReal
  have hg : Measurable g := (hp.comp measurable_packOrdinaryState).ennreal_toReal
  have hpNotTop (y : State) : p (packOrdinaryState y) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hBound _)
  have hg₀ (y : State) : 0 ≤ g y := ENNReal.toReal_nonneg
  have hg₁ (y : State) : g y ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hBound (packOrdinaryState y))
  have hgLp : MemLp g 2 m :=
    MemLp.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      simpa [Real.norm_of_nonneg (hg₀ y)] using hg₁ y)
  let gLp := hgLp.toLp g
  have hγ : (gLp : State → ℝ) =ᵐ[m] g := hgLp.coeFn_toLp
  refine (Lp.ae_eq_of_forall_setIntegral_eq (K bB) gLp (by norm_num) (by norm_num)
    (fun _ _ _ ↦ ((Lp.memLp (K bB)).integrable (by norm_num)).integrableOn)
    (fun _ _ _ ↦ ((Lp.memLp gLp).integrable (by norm_num)).integrableOn) ?_).trans hγ
  intro A hA _
  rw [← stateIndicatorL2_inner hA]
  have hRect := actualKilledL2_rectangle μ G b H s hA hB
  change ⟪stateIndicatorL2 hA,K bB⟫_ℝ = (exactKilledStatePair μ G b H s (A ×ˢ B)).toReal at hRect
  rw [hRect,exactKilledStatePair,Measure.map_apply (measurable_exactStatePairSample μ G b H s) (hA.prod hB),
    Measure.restrict_apply ((hA.prod hB).preimage (measurable_exactStatePairSample μ G b H s))]
  let r : J → ℝ := fun _ ↦ 0
  let PastA : Set (MarkovPastIndex J → ℝ) :=
    (fun a ↦ unpackLatentState (fun i ↦ a (.inl (),i))) ⁻¹' A
  have hPastA : MeasurableSet PastA := hA.preimage
    (measurable_unpackLatentState.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  have hPre : trueMarkovPast μ G b H 0 r ⁻¹' PastA = latentStateSample μ G b H 0 ⁻¹' A := rfl
  have hAt0 := hWitness 0 r (fun _ ↦ le_rfl) PastA hPastA
  rw [hPre,zero_add] at hAt0
  have hAE : (exactStatePairSample μ G b H s ⁻¹' (A ×ˢ B) ∩ killedOnPath μ G b H s : Set Ω) =ᵐ[μ]
      ((latentStateSample μ G b H 0 ⁻¹' A) ∩
        (shiftedActualAlive μ G b H 0 s ∩ latentStateSample μ G b H s ⁻¹' B) : Set Ω) := by
    filter_upwards [ae_shiftedAlive_at_zero μ ν G b H R hs] with ω hω
    apply propext
    have hC : ω ∈ shiftedActualAlive μ G b H 0 s ↔ ω ∈ killedOnPath μ G b H s := Iff.of_eq hω
    change ((latentStateSample μ G b H 0 ω ∈ A ∧ latentStateSample μ G b H s ω ∈ B) ∧
      ω ∈ killedOnPath μ G b H s) ↔
      (latentStateSample μ G b H 0 ω ∈ A ∧
        (ω ∈ shiftedActualAlive μ G b H 0 s ∧ latentStateSample μ G b H s ω ∈ B))
    rw [hC]
    tauto
  rw [measure_congr hAE,hAt0]
  have hY := measurable_latentStateSample μ G b H 0
  have hUp :
      (∫⁻ y in A, p (packOrdinaryState y) ∂m) =
        (∫⁻ ω in latentStateSample μ G b H 0 ⁻¹' A, p (sampledLatentCoordinates μ G b H 0 ω) ∂μ) := by
    change (∫⁻ y in A, p (packOrdinaryState y) ∂μ.map (latentStateSample μ G b H 0)) = _
    rw [Measure.restrict_map hY hA]
    exact (lintegral_map (f := fun y : State ↦ p (packOrdinaryState y))
      (μ := μ.restrict (latentStateSample μ G b H 0 ⁻¹' A))
      (hp.comp measurable_packOrdinaryState) hY).trans
        (lintegral_congr (fun ω ↦ congrArg p (pack_actualState μ G b H 0 ω)))
  rw [← hUp,integral_congr_ae (ae_restrict_of_ae hγ)]
  have hInt : Integrable g (m.restrict A) := (hgLp.integrable (by norm_num)).restrict
  have hStay : 0 ≤ᵐ[m.restrict A] g := ae_of_all _ hg₀
  have hLin : (∫⁻ y in A, ENNReal.ofReal (g y) ∂m) =
      ∫⁻ y in A, p (packOrdinaryState y) ∂m := by
    apply lintegral_congr
    intro y
    exact ENNReal.ofReal_toReal (hpNotTop y)
  rw [← hLin,← ofReal_integral_eq_lintegral_ofReal hInt hStay,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hStay)]

#print axioms actualKilledL2_terminal_indicator_readback

end PositiveHurstFBM
