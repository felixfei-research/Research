import FBMHeadAffineReadback
import FBMKilledKernelReadback

/-!
The actual future conditional mean shifts by the manuscript's exact
one H-slow perturbation. The observed shift is -exp(-H*t), not a
uniform vertical translation or a simultaneous change of fast drivers.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

theorem pack_shiftHhead (d : ℝ) (y : State) :
    packOrdinaryState (shift d y) = addLatentCoordinate (.inl true) (-d) (packOrdinaryState y) := by
  funext i
  rcases i with i|k
  · cases i <;> simp [packOrdinaryState,addLatentCoordinate,shift,slowNormal,sub_eq_add_neg]
  · simp [packOrdinaryState,addLatentCoordinate,shift,fastNormal]

theorem printedObservationCoeff_at_Hhead (H : PositiveHurst) :
    printedObservationCoeff H (.inl true) = sigma H.h true := by
  have hFast (i : Bool) : printedFastCoordCoeff H i (.inl true) = 0 := rfl
  simp [printedObservationCoeff,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_single,
    Pi.single_eq_of_ne,hFast]

theorem genuine_markov_mean_unit_shift (H : PositiveHurst) {u : ℝ} (hu : 0 ≤ u) :
    (endpointCross H u (genuineFutureCoeff H none)) (.inl true) * (-delta H.h) =
      -Real.exp (-H.h*u) := by
  rw [endpointCross_at_slow H hu,show genuineFutureCoeff H none = printedObservationCoeff H from rfl,
    printedObservationCoeff_at_Hhead]
  have hσ : sigma H.h true ≠ 0 := (paper_sigma_pos H true).ne'
  have hRate : slowRate H.h true = H.h := by simp [slowRate]
  rw [slowDrift,hRate,delta,one_div]
  field_simp [hσ] <;> ring

def futureHheadTranslate {K : Type*} (H : PositiveHurst) (u : K → ℝ) (d : ℝ)
    (z : MarkovFutureIndex K → ℝ) : MarkovFutureIndex K → ℝ :=
  fun p ↦ z p + (endpointCross H (u p.1) (genuineFutureCoeff H p.2)) (.inl true) * d

theorem measurable_futureHheadTranslate {K : Type*} (H : PositiveHurst) (u : K → ℝ) (d : ℝ) :
    Measurable (futureHheadTranslate H u d) := by
  apply measurable_pi_iff.mpr
  intro p
  have hEval : Measurable (fun z : MarkovFutureIndex K → ℝ ↦ z p) :=
    measurable_pi_apply (X := fun _ : MarkovFutureIndex K ↦ ℝ) p
  exact hEval.add_const _

theorem futureHheadTranslate_zero {K : Type*} (H : PositiveHurst) (u : K → ℝ)
    (z : MarkovFutureIndex K → ℝ) : futureHheadTranslate H u 0 z = z := by
  funext p
  simp [futureHheadTranslate]

def unitShiftFutureSkeleton {K : Type*} (H : PositiveHurst) (u : K → ℝ)
    (z : MarkovFutureIndex K → ℝ) : MarkovFutureIndex K → ℝ :=
  futureHheadTranslate H u (-delta H.h) z

theorem measurable_unitShiftFutureSkeleton {K : Type*} (H : PositiveHurst) (u : K → ℝ) :
    Measurable (unitShiftFutureSkeleton H u) :=
  measurable_futureHheadTranslate H u _

theorem unitShiftFutureSkeleton_observed {K : Type*} (H : PositiveHurst) (u : K → ℝ)
    (hu : ∀ k, 0 ≤ u k) (z : MarkovFutureIndex K → ℝ) (k : K) :
    unitShiftFutureSkeleton H u z (k,none) = z (k,none) - Real.exp (-H.h*(u k)) := by
  unfold unitShiftFutureSkeleton futureHheadTranslate
  rw [genuine_markov_mean_unit_shift H (hu k)]
  exact (sub_eq_add_neg _ _).symm

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

private theorem markov_sample_add_ae (x y : WhiteChannels) :
    isonormalSample μ G b (x+y) =ᵐ[μ]
      (fun ω ↦ isonormalSample μ G b x ω + isonormalSample μ G b y ω) := by
  let A := latentWhiteRealization μ G b
  have he := ae_isonormalSample μ G b (x+y)
  change isonormalSample μ G b (x+y) =ᵐ[μ] A (x+y) at he
  rw [map_add] at he
  filter_upwards [he,Lp.coeFn_add (A x) (A y),(ae_isonormalSample μ G b x).symm,
    (ae_isonormalSample μ G b y).symm] with ω h₀ h₁ h₂ h₃
  simp only [Pi.add_apply] at h₁
  rw [h₀,h₁,h₂,h₃]

theorem actual_markov_skeleton_Hhead_affine_product {J K : Type*} [Countable J] [Countable K]
    (H : PositiveHurst) (u : K → ℝ) (hu : ∀ k, 0 ≤ u k) :
    ∃ W : MarkovFutureIndex K → LatentSampleSpace → ℝ, (∀ p, Measurable (W p)) ∧
      (∀ p x d, W p (addLatentCoordinate (.inl true) d x) =
        W p x + (endpointCross H (u p.1) (genuineFutureCoeff H p.2)) (.inl true)*d) ∧
      ∀ t (r : J → ℝ), (∀ j, r j ≤ t) →
      μ.map (fun ω ↦ (trueMarkovPast μ G b H t r ω,trueMarkovFuture μ G b H t u ω)) =
        ((μ.map (trueMarkovPast μ G b H t r)).prod
          (μ.map (trueMarkovFutureInnovation μ G b H t u))).map (trueMarkovMeanAdd W) := by
  have hPick (p : MarkovFutureIndex K) := uniform_coordinateAffine_readback μ G b
    (endpointCross H (u p.1) (genuineFutureCoeff H p.2)) (.inl true)
  choose W hW hAffine hR using hPick
  refine ⟨W,hW,(fun p x d ↦ hAffine p d x),?_⟩
  intro t r hr
  let L := trueMarkovPast μ G b H t r
  let V := trueMarkovFuture μ G b H t u
  let N := trueMarkovFutureInnovation μ G b H t u
  let Z := trueMarkovMeanAdd (J := J) W
  have hR' (p : MarkovFutureIndex K) :
      W p ∘ sampledLatentCoordinates μ G b H t =ᵐ[μ]
        isonormalSample μ G b (stateFrame H t (endpointCross H (u p.1) (genuineFutureCoeff H p.2))) :=
    hR p (stateFrame H t) (latentVector H t) (stateFrame_single H t)
  have hV (p : MarkovFutureIndex K) :
      (fun ω ↦ V ω p) =ᵐ[μ] (fun ω ↦
        W p (sampledLatentCoordinates μ G b H t ω) + N ω p) := by
    let a := stateFrame H t (endpointCross H (u p.1) (genuineFutureCoeff H p.2))
    let d := fullMarkovInnovation H t (u p.1) (genuineFutureCoeff H p.2)
    have he : stateFrame H (t+u p.1) (genuineFutureCoeff H p.2) = a+d := by
      unfold a d fullMarkovInnovation
      abel
    have hAdd := markov_sample_add_ae μ G b a d
    rw [← he] at hAdd
    filter_upwards [hAdd,(hR' p).symm] with ω h₀ h₁
    exact h₀.trans (congrArg (fun a : ℝ ↦ a + N ω p) h₁)
  have hCouple : (fun ω ↦ (L ω,V ω)) =ᵐ[μ] Z ∘ (fun ω ↦ (L ω,N ω)) := by
    filter_upwards [ae_all_iff.mpr hV] with ω he
    exact congrArg (Prod.mk (L ω)) (funext he)
  have hmL : Measurable L := measurable_pi_iff.mpr (fun _ ↦ measurable_isonormalSample μ G b _)
  have hmN : Measurable N := measurable_pi_iff.mpr (fun _ ↦ measurable_isonormalSample μ G b _)
  have hProd : μ.map (fun ω ↦ (L ω,N ω)) = (μ.map L).prod (μ.map N) := by
    apply white_orthogonal_family_product μ G b
    intro i p
    have hPrior : withPresentClock t r i.1 ≤ t := by
      rcases i.1 with a|j
      · exact le_rfl
      · exact hr j
    exact fullMarkovInnovation_orthogonal_past H hPrior (hu p.1) i.2 (genuineFutureCoeff H p.2)
  change μ.map (fun ω ↦ (L ω,V ω)) = ((μ.map L).prod (μ.map N)).map Z
  rw [Measure.map_congr hCouple,← Measure.map_map (measurable_trueMarkovMeanAdd hW) (hmL.prodMk hmN),
    hProd]

theorem actual_markov_skeleton_Hhead_affine_homogeneous_product {J K : Type*} [Countable J] [Countable K]
    (H : PositiveHurst) (u : K → ℝ) (hu : ∀ k, 0 ≤ u k) :
    ∃ W : MarkovFutureIndex K → LatentSampleSpace → ℝ, (∀ p, Measurable (W p)) ∧
      (∀ p x d, W p (addLatentCoordinate (.inl true) d x) =
        W p x + (endpointCross H (u p.1) (genuineFutureCoeff H p.2)) (.inl true)*d) ∧
      ∀ t (r : J → ℝ), (∀ j, r j ≤ t) →
      μ.map (fun ω ↦ (trueMarkovPast μ G b H t r ω,trueMarkovFuture μ G b H t u ω)) =
        ((μ.map (trueMarkovPast μ G b H t r)).prod
          (μ.map (trueMarkovFutureInnovation μ G b H 0 u))).map (trueMarkovMeanAdd W) := by
  obtain ⟨W,hW,hAffine,h⟩ := actual_markov_skeleton_Hhead_affine_product (J := J) μ G b H u hu
  refine ⟨W,hW,hAffine,?_⟩
  intro t r hr
  specialize h t r hr
  rw [trueMarkovFutureInnovation_same_law μ G b H t 0 u hu] at h
  exact h

#print axioms genuine_markov_mean_unit_shift
#print axioms actual_markov_skeleton_Hhead_affine_homogeneous_product

end PositiveHurstFBM
