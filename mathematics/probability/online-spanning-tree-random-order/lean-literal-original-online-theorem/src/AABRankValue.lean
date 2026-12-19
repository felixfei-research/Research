import AABRankMeasurable
import AABRankFubini
import AABRepairOnlineUpper
open MeasureTheory ProbabilityTheory Set Function Finset Filter OnlineTreeControl SimpleGraph
open scoped ENNReal BigOperators
noncomputable section
namespace AABRank
open Classical AABFluid
set_option maxHeartbeats 1800000
local instance (n : ℕ) : MeasurableSpace (Option (Fin n)) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
variable {n : ℕ}
attribute [local irreducible] shadowPurchasedList shadowTotal selectedGraph actualVirtualReplay

def canonicalRaw (r : RankTape (Nedge n)) : OfferSample (CompleteEdge n) :=
  scheduledRaw _ (canonical,r)

theorem canonicalRaw_measurable (n : ℕ) : Measurable (canonicalRaw (n:=n)) :=
  (scheduledRaw_preserving (CompleteEdge n)).measurable.comp
    (measurable_const.prodMk measurable_id)

def rankConnected (R : RankDecision n) (r : RankTape (Nedge n)) : Prop :=
  (selectedGraph n (shadowPurchasedList (rawFromRank R) (canonicalRaw r))).Connected

def rankCost (R : RankDecision n) (r : RankTape (Nedge n)) : ℝ :=
  shadowTotal (rawFromRank R) (canonicalRaw r)

def rankSpanningPolicy (R : RankDecision n) : Prop :=
  (∀ e, Measurable (R e)) ∧ ∀ᵐ r ∂rankTapeLaw (Nedge n), rankConnected R r

def rankExpectedCosts (n : ℕ) : Set ℝ :=
  {C | ∃ R : RankDecision n, rankSpanningPolicy R ∧ C = ∫ r, rankCost R r ∂rankTapeLaw (Nedge n)}

theorem raw_integral_schedule (D : Decision n) (hD : ∀ e, Measurable (D e)) :
    (∫ u,shadowTotal D u ∂genuineMarkedArrival (CompleteEdge n)) =
      ∫ s, ∫ r, shadowTotal D (scheduledRaw (CompleteEdge n) (s,r)) ∂rankTapeLaw (Nedge n)
        ∂sortedLaw (Nedge n) := by
  have H := scheduledRaw_preserving (CompleteEdge n)
  have hi := shadowTotal_integrable D hD
  have hi' : Integrable (shadowTotal D) (Measure.map (scheduledRaw (CompleteEdge n))
      ((sortedLaw (Nedge n)).prod (rankTapeLaw (Nedge n)))) := H.map_eq.symm ▸ hi
  rw [← H.map_eq, integral_map H.measurable.aemeasurable hi'.aestronglyMeasurable]
  exact integral_prod _ (hi'.comp_measurable H.measurable)

theorem raw_connected_iff_schedule (D : Decision n) (hD : ∀ e, Measurable (D e)) :
    (∀ᵐ u ∂genuineMarkedArrival (CompleteEdge n), (selectedGraph n (shadowPurchasedList D u)).Connected) ↔
    ∀ᵐ s ∂sortedLaw (Nedge n), ∀ᵐ r ∂rankTapeLaw (Nedge n),
      (selectedGraph n (shadowPurchasedList D (scheduledRaw _ (s,r)))).Connected := by
  let P (u : OfferSample (CompleteEdge n)) := (selectedGraph n (shadowPurchasedList D u)).Connected
  let F := scheduledRaw (CompleteEdge n)
  have hP : MeasurableSet {u | P u} := shadowConnected_measurable D hD
  have H := scheduledRaw_preserving (CompleteEdge n)
  change (∀ᵐ u ∂genuineMarkedArrival (CompleteEdge n), P u) ↔ _
  rw [← H.map_eq, ae_map_iff H.measurable.aemeasurable hP]
  exact Measure.ae_prod_iff_ae_ae (H.measurable hP)

theorem schedule_good (k : ℕ) : ∀ᵐ s ∂sortedLaw k, StrictMono s ∧ ∀ i, s i ≤ 1 := by
  filter_upwards [strict_sorted_ae k, sorted_bounded k] with s h h' using ⟨h,h'⟩

theorem rawFromRank_spans (R : RankDecision n) (hR : rankSpanningPolicy R) :
    trueSpanningPolicy (rawFromRank R) := by
  have hD := rawFromRank_measurable hR.1
  refine ⟨hD,(raw_connected_iff_schedule _ hD).2 ?_⟩
  filter_upwards [schedule_good (Nedge n)] with s hs
  filter_upwards [hR.2] with r hr
  have hp := (rank_schedule_invariance ((r.1,s),r.2) canonical hs.1 (canonical_strict _) hs.2
    canonical_le_one R).1
  change (selectedGraph n (shadowPurchasedList (rawFromRank R) (canonicalRaw r))).Connected at hr
  change (selectedGraph n (shadowPurchasedList (rawFromRank R) (scheduledRaw _ (s,r)))).Connected
  exact hp ▸ hr

theorem rawFromRank_cost (R : RankDecision n) (hR : ∀ e, Measurable (R e)) :
    (∫ u,shadowTotal (rawFromRank R) u ∂genuineMarkedArrival (CompleteEdge n)) =
      ∫ r,rankCost R r ∂rankTapeLaw (Nedge n) := by
  rw [raw_integral_schedule _ (rawFromRank_measurable hR)]
  have hEq :
      (fun s => ∫ r, shadowTotal (rawFromRank R) (scheduledRaw _ (s,r)) ∂rankTapeLaw (Nedge n))
        =ᵐ[sortedLaw (Nedge n)]
      (fun _ => ∫ r,rankCost R r ∂rankTapeLaw (Nedge n)) := by
    filter_upwards [schedule_good (Nedge n)] with s hs
    apply integral_congr_ae
    exact ae_of_all _ fun r =>
      (rank_schedule_invariance ((r.1,s),r.2) canonical hs.1 (canonical_strict _) hs.2
        canonical_le_one R).2.symm
  rw [integral_congr_ae hEq, integral_const]
  simp [Measure.real]

theorem rank_costs_subset (n : ℕ) : rankExpectedCosts n ⊆ trueSpanningExpectedCosts n := by
  rintro _ ⟨R,hR,rfl⟩
  exact ⟨rawFromRank R,rawFromRank_spans R hR,(rawFromRank_cost R hR.1).symm⟩

theorem frozen_rank_ae (D : Decision n) (hD : trueSpanningPolicy D) :
    ∀ᵐ s ∂sortedLaw (Nedge n),
      rankSpanningPolicy (freezeSchedule D s) ∧
      (∫ r,rankCost (freezeSchedule D s) r ∂rankTapeLaw (Nedge n)) =
      ∫ r,shadowTotal D (scheduledRaw _ (s,r)) ∂rankTapeLaw (Nedge n) := by
  filter_upwards [schedule_good (Nedge n), (raw_connected_iff_schedule D hD.1).mp hD.2]
    with s hs hCon
  refine ⟨⟨freezeSchedule_measurable D hD.1 s,?_⟩,?_⟩
  · filter_upwards [hCon] with r hr
    have hp := (frozen_schedule_invariance ((r.1,s),r.2) canonical hs.1
      (canonical_strict _) canonical_le_one D).1
    change (selectedGraph n (shadowPurchasedList (rawFromRank (freezeSchedule D s)) (canonicalRaw r))).Connected
    exact hp.symm ▸ hr
  · apply integral_congr_ae
    exact ae_of_all _ fun r =>
      (frozen_schedule_invariance ((r.1,s),r.2) canonical hs.1
        (canonical_strict _) canonical_le_one D).2

theorem rank_value_eq_raw (n : ℕ) :
    sInf (rankExpectedCosts n) = trueSpanningExpectedValue n := by
  have hb := (trueSpanningExpectedCosts_bddBelow n).mono (rank_costs_subset n)
  unfold trueSpanningExpectedValue
  by_cases hne : (trueSpanningExpectedCosts n).Nonempty
  · have hhne := hne
    obtain ⟨_, D,hD,-⟩ := hhne
    obtain ⟨s,hs⟩ := (frozen_rank_ae D hD).exists
    have hrne : (rankExpectedCosts n).Nonempty := ⟨_,freezeSchedule D s,hs.1,rfl⟩
    apply le_antisymm
    · apply le_csInf hne
      rintro _ ⟨P,hP,rfl⟩
      rw [raw_integral_schedule P hP.1]
      have H := scheduledRaw_preserving (CompleteEdge n)
      have hm : Integrable (shadowTotal P) (Measure.map (scheduledRaw (CompleteEdge n))
          ((sortedLaw (Nedge n)).prod (rankTapeLaw (Nedge n)))) :=
        H.map_eq.symm ▸ shadowTotal_integrable P hP.1
      have hj := (hm.comp_measurable H.measurable).integral_prod_left
      have hc : Integrable (fun _ : Times (Nedge n) => sInf (rankExpectedCosts n)) (sortedLaw (Nedge n)) :=
        integrable_const _
      have hd : (fun _ : Times (Nedge n) => sInf (rankExpectedCosts n)) ≤ᵐ[sortedLaw (Nedge n)]
          fun s => ∫ r,shadowTotal P (scheduledRaw _ (s,r)) ∂rankTapeLaw (Nedge n) := by
        filter_upwards [frozen_rank_ae P hP] with s hs
        exact (csInf_le hb ⟨freezeSchedule P s,hs.1,rfl⟩).trans_eq hs.2
      have he := integral_mono_ae hc hj hd
      simpa [integral_const,Measure.real] using he
    · apply le_csInf hrne
      intro b hb'
      exact csInf_le (trueSpanningExpectedCosts_bddBelow n) (rank_costs_subset n hb')
  · have h1 : trueSpanningExpectedCosts n = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have h2 : rankExpectedCosts n = ∅ := Set.subset_empty_iff.mp (h1 ▸ rank_costs_subset n)
    rw [h1,h2]
#print axioms rank_value_eq_raw
#print axioms rawFromRank_cost
#print axioms frozen_rank_ae
end AABRank
