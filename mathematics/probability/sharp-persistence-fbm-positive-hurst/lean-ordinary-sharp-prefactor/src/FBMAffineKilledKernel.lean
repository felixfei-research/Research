import FBMActualUnitShift

/-!
The exact fBM killed probability as a Borel function of the true
compressed state, uniformly allowing a deterministic shift of the
H head. The shift changes only its initial value and leaves the whole
past test and independent future innovation law unchanged.
-/

noncomputable section
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

theorem addLatentCoordinate_zero (c : LatentCoordinate) (x : LatentSampleSpace) :
    addLatentCoordinate c 0 x = x := by
  funext i
  by_cases h : i = c <;> simp [addLatentCoordinate,h]

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem actual_affine_killed_probability {J : Type*} [Countable J]
    (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) {B : Set State} (hB : MeasurableSet B) :
    ∃ p : LatentSampleSpace → ℝ≥0∞, Measurable p ∧ (∀ y, p y ≤ 1) ∧
      ∀ t (r : J → ℝ), (∀ j, r j ≤ t) →
      ∀ (A : Set (MarkovPastIndex J → ℝ)), MeasurableSet A → ∀ d : ℝ,
        μ ((trueMarkovPast μ G b H t r ⁻¹' A) ∩
          ((futureHheadTranslate H (trueWallClockTime s) d ∘
            trueMarkovFuture μ G b H t (trueWallClockTime s)) ⁻¹' wallFutureTest B)) =
          ∫⁻ ω in trueMarkovPast μ G b H t r ⁻¹' A,
            p (addLatentCoordinate (.inl true) d (sampledLatentCoordinates μ G b H t ω)) ∂μ := by
  let u := trueWallClockTime s
  let E := μ.map (trueMarkovFutureInnovation μ G b H 0 u)
  have hE : Measurable (trueMarkovFutureInnovation μ G b H 0 u) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _
  letI : IsProbabilityMeasure E := Measure.isProbabilityMeasure_map hE.aemeasurable
  obtain ⟨W,hW,hAffine,hMarkov⟩ := actual_markov_skeleton_Hhead_affine_homogeneous_product
    (J := J) μ G b H u (trueWallClockTime_nonneg hs)
  let F (y : LatentSampleSpace × (MarkovFutureIndex (TrueWallClock s) → ℝ)) :=
    fun p ↦ W p y.1 + y.2 p
  have hF : Measurable F := by
    apply measurable_pi_iff.mpr
    intro p
    have hEval : Measurable (fun z : MarkovFutureIndex (TrueWallClock s) → ℝ ↦ z p) :=
      measurable_pi_apply (X := fun _ : MarkovFutureIndex (TrueWallClock s) ↦ ℝ) p
    exact ((hW p).comp measurable_fst).add (hEval.comp measurable_snd)
  let S := F ⁻¹' wallFutureTest B
  have hS : MeasurableSet S := (measurableSet_wallFutureTest hB).preimage hF
  let p (y : LatentSampleSpace) := E (Prod.mk y ⁻¹' S)
  have hp : Measurable p := measurable_measure_prodMk_left hS
  have hBound (y : LatentSampleSpace) : p y ≤ 1 := by
    have h := measure_mono (μ := E) (subset_univ (Prod.mk y ⁻¹' S))
    simpa only [p,measure_univ] using h
  refine ⟨p,hp,hBound,?_⟩
  intro t r hr A hA d
  let L := trueMarkovPast μ G b H t r
  let V := trueMarkovFuture μ G b H t u
  let D := futureHheadTranslate H u d
  let Z := trueMarkovMeanAdd (J := J) W
  let m := μ.map L
  let read (x : MarkovPastIndex J → ℝ) (i : LatentCoordinate) := x (.inl (),i)
  let Q := addLatentCoordinate (.inl true) d
  have hmL : Measurable L := measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _
  have hmV : Measurable V := measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _
  have hD : Measurable D := measurable_futureHheadTranslate H u d
  have hQ : Measurable Q := measurable_addLatentCoordinate (.inl true) d
  have hRead : Measurable read := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hLaw : μ.map (fun ω ↦ (L ω,V ω)) = (m.prod E).map Z := hMarkov t r hr
  have hBtest : MeasurableSet (wallFutureTest (s := s) B) := measurableSet_wallFutureTest hB
  have hMapSet : MeasurableSet (A ×ˢ (D ⁻¹' wallFutureTest B)) := hA.prod (hBtest.preimage hD)
  have hOne : ((L ⁻¹' A) ∩ ((D ∘ V) ⁻¹' wallFutureTest B) : Set Ω) =
      ((fun ω ↦ (L ω,V ω)) ⁻¹' (A ×ˢ (D ⁻¹' wallFutureTest B)) : Set Ω) := rfl
  change μ ((L ⁻¹' A) ∩ ((D ∘ V) ⁻¹' wallFutureTest B)) =
    ∫⁻ ω in L ⁻¹' A, p (Q (sampledLatentCoordinates μ G b H t ω)) ∂μ
  rw [hOne,← Measure.map_apply (hmL.prodMk hmV) hMapSet,hLaw,
    Measure.map_apply (measurable_trueMarkovMeanAdd hW) hMapSet,
    Measure.prod_apply (hMapSet.preimage (measurable_trueMarkovMeanAdd hW))]
  have hFshift (x : MarkovPastIndex J → ℝ) (z : MarkovFutureIndex (TrueWallClock s) → ℝ) :
      D (Z (x,z)).2 = F (Q (read x),z) := by
    funext i
    have hx := hAffine i (read x) d
    change W i (read x)+z i+(endpointCross H (u i.1) (genuineFutureCoeff H i.2)) (.inl true)*d =
      W i (Q (read x))+z i
    change W i (Q (read x)) = _ at hx
    rw [hx]
    abel
  have hPoint (x : MarkovPastIndex J → ℝ) :
      E (Prod.mk x ⁻¹' (Z ⁻¹' (A ×ˢ (D ⁻¹' wallFutureTest B)))) =
        A.indicator (fun x ↦ p (Q (read x))) x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      congr 1
      ext z
      change (x ∈ A ∧ D (Z (x,z)).2 ∈ wallFutureTest B) ↔ F (Q (read x),z) ∈ wallFutureTest B
      rw [hFshift x z]
      simp [hx]
    · rw [Set.indicator_of_notMem hx]
      have hEmpty : Prod.mk x ⁻¹' (Z ⁻¹' (A ×ˢ (D ⁻¹' wallFutureTest B))) = ∅ := by
        ext z
        change (x ∈ A ∧ D (Z (x,z)).2 ∈ wallFutureTest B) ↔ z ∈ (∅ : Set _)
        simp [hx]
      rw [hEmpty,measure_empty]
  calc
    _ = ∫⁻ x, A.indicator (fun x ↦ p (Q (read x))) x ∂m := lintegral_congr hPoint
    _ = _ := by
      rw [lintegral_indicator hA]
      change (∫⁻ x in A, p (Q (read x)) ∂μ.map L) = _
      rw [Measure.restrict_map hmL hA]
      exact lintegral_map (f := fun x ↦ p (Q (read x))) ((hp.comp hQ).comp hRead) hmL

#print axioms actual_affine_killed_probability

end PositiveHurstFBM
