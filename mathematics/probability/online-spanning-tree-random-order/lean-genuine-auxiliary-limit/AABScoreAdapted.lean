import AABCenteredConditional
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1800000

variable {E : Type*} [Fintype E]

def currentOffers (t : ℝ) (u : OfferSample E) : OfferSample E :=
  fun i => if (u i).1 ≤ t then u i else (2,0)

theorem current_coordinate_past (t : ℝ) (i : E) :
    @Measurable _ _ (markedPast E t) _ (fun u : OfferSample E => currentOffers t u i) := by
  intro S hS
  let P : Set (ℝ × ℝ) := (fun z : ℝ × ℝ => if z.1 ≤ t then z else (2,0)) ⁻¹' S
  have hP : seenCensored t P := by
    constructor
    · apply MeasurableSet.preimage hS
      exact measurable_id.piecewise (measurableSet_le measurable_fst measurable_const) measurable_const
    · by_cases h : (2,0) ∈ S
      · left
        intro z hz
        have hz' : ¬z.1 ≤ t := not_le_of_gt hz.1
        simpa [P,hz'] using h
      · right
        apply Set.disjoint_left.mpr
        intro z hz hzP
        have hz' : ¬z.1 ≤ t := not_le_of_gt hz.1
        exact h (by simpa [P,hz'] using hzP)
  apply MeasurableSpace.measurableSet_generateFrom
  let V : E → Set (ℝ × ℝ) := fun e => if e=i then P else univ
  refine ⟨V,fun e => ?_,?_⟩
  · by_cases he : e = i
    · simpa [V,he] using hP
    · simpa [V,he] using
        (show seenCensored t univ from ⟨MeasurableSet.univ,Or.inl (subset_univ _)⟩)
  · ext u
    change (u i ∈ P) ↔ _
    rw [mem_univ_pi]
    constructor
    · intro hu e
      by_cases he : e=i
      · subst e; simpa [V] using hu
      · simp [V,he]
    · intro hu
      simpa [V] using hu i

theorem current_offers_past (t : ℝ) :
    @Measurable _ _ (markedPast E t) _ (currentOffers t : OfferSample E → OfferSample E) := by
  letI : MeasurableSpace (OfferSample E) := markedPast E t
  exact @measurable_pi_lambda _ _ _ (markedPast E t) _ _ (current_coordinate_past t)

omit [Fintype E] in theorem prior_current_reconstruct (a t : ℝ) (hat : a ≤ t) (ht : t ≤ 1)
    (u : OfferSample E) : priorOffers a (currentOffers t u) = priorOffers a u := by
  funext e
  by_cases he : (u e).1 ≤ t
  · simp [priorOffers,currentOffers,he]
  · have hn : ¬(u e).1 < a := fun hh => he (hh.le.trans hat)
    have hn' : ¬(2:ℝ) < a := by linarith
    simp [priorOffers,currentOffers,he,hn,hn']

omit [Fintype E] in theorem replayJump_current_reconstruct (t : ℝ) (ht : t ≤ 1)
    (F : Replay E) (u : OfferSample E) (e : E) :
    replayJump t F (currentOffers t u) e = replayJump t F u e := by
  by_cases he : (u e).1 ≤ t
  · have hV : currentOffers t u e = u e := by simp [currentOffers,he]
    unfold replayJump
    simp only [hV,prior_current_reconstruct (u e).1 t he ht]
  · have hV : currentOffers t u e = (2,0) := by simp [currentOffers,he]
    have ht2 : (2:ℝ) ∉ Ioc 0 t := fun h => by linarith [h.2]
    have ht' : (u e).1 ∉ Ioc 0 t := fun h => he h.2
    simp only [replayJump,hV,if_neg ht2,if_neg ht']

theorem rate_current_reconstruct (a t : ℝ) (hat : a ≤ t) (ht : t ≤ 1)
    (F : Replay E) (u : OfferSample E) :
    replayRate F (currentOffers t u) a = replayRate F u a := by
  have h (e : E) : a ≤ (currentOffers t u e).1 ↔ a ≤ (u e).1 := by
    by_cases he : (u e).1 ≤ t
    · simp [currentOffers,he]
    · have h1 : a ≤ (u e).1 := hat.trans (le_of_not_ge he)
      have h2 : a ≤ (2:ℝ) := by linarith
      simp [currentOffers,he,h1,h2]
  simp only [replayRate,h,prior_current_reconstruct a t hat ht]

theorem replayTerminalError_current (t : ℝ) (ht : t ≤ 1)
    (F : Replay E) (u : OfferSample E) :
    replayTerminalError t F (currentOffers t u) = replayTerminalError t F u := by
  unfold replayTerminalError
  simp only [replayJump_current_reconstruct t ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with a ha
  exact rate_current_reconstruct a t ha.2 ht F u

theorem replayTerminalError_measurable (t : ℝ) (F : Replay E) (hF : ∀ e, Measurable (F e)) :
    Measurable (replayTerminalError t F) := by
  unfold replayTerminalError
  exact (Finset.measurable_sum _ (fun e _ => replayJump_measurable t F hF e)).sub
    ((replayRate_measurable F hF).stronglyMeasurable.integral_prod_right').measurable

theorem replayTerminalError_adapted (t : ℝ) (ht : t ≤ 1) (F : Replay E)
    (hF : ∀ e, Measurable (F e)) :
    @Measurable _ _ (markedPast E t) _ (replayTerminalError t F) := by
  have he : replayTerminalError t F = replayTerminalError t F ∘ currentOffers t :=
    funext (fun u => (replayTerminalError_current t ht F u).symm)
  rw [he]
  exact (replayTerminalError_measurable t F hF).comp (current_offers_past t)

theorem replayTerminalError_norm_le (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1)
    (F : Replay E) (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ e z, ‖F e z‖ ≤ K) (u : OfferSample E) :
    ‖replayTerminalError t F u‖ ≤ replayLeftBound E t K := by
  unfold replayTerminalError replayLeftBound
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) =>
      replayJump_norm_le t F K hK hbound u e)
  · have he : ∀ᵐ a ∂windowVolume t, ‖replayRate F u a‖ ≤ replayRateBound E t K := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with a ha
      exact replayRate_norm_le F K hK hbound ha.2 ht1 u
    simpa only [windowVolume_real_mass t ht] using norm_integral_le_of_norm_le_const he

def sampledMarkedFiltration (E : Type*) [Fintype E] (τ : ℕ → ℝ) (hτ : Monotone τ) :
    Filtration ℕ (inferInstance : MeasurableSpace (OfferSample E)) :=
  ⟨fun i => markedPast E (τ i),fun _ _ hij => markedPast_mono (hτ hij),fun i => markedPast_le (τ i)⟩

theorem actual_sampled_replay_martingale (τ : ℕ → ℝ) (hτ : Monotone τ)
    (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ e z, ‖F e z‖ ≤ K) :
    Martingale (fun i => replayTerminalError (τ i) F)
      (sampledMarkedFiltration E τ hτ) (genuineMarkedArrival E) := by
  let m := genuineMarkedArrival E
  let p (i : ℕ) := replayTerminalError (τ i) F
  have hint (i : ℕ) : Integrable (p i) m :=
    Integrable.of_bound (replayTerminalError_measurable (τ i) F hF).aestronglyMeasurable
      (replayLeftBound E (τ i) K)
      (ae_of_all _ (replayTerminalError_norm_le (τ i) (h0 i) (h1 i) F K hK hbound))
  refine martingale_of_setIntegral_eq_succ (f:=p)
    (fun i => (replayTerminalError_adapted (τ i) (h1 i).le F hF).stronglyMeasurable) hint ?_
  · intro i C hC
    have hC' : MeasurableSet C := markedPast_le (τ i) C hC
    have he := actual_centered_past_increment (τ i) (τ (i+1))
      (h0 i) (hτ (Nat.le_succ i)) (h1 (i+1)) C hC F hF K hK hbound
    change (∫ u,C.indicator (fun v => p (i+1) v - p i v) u ∂m) = 0 at he
    rw [integral_indicator hC',integral_sub (hint (i+1)).integrableOn (hint i).integrableOn] at he
    linarith only [he]

#print axioms actual_sampled_replay_martingale
#print axioms replayTerminalError_adapted
end AABFluid
