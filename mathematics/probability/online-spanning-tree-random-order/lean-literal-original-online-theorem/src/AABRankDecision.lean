import AABRankPrefix
open MeasureTheory ProbabilityTheory Set Function Finset Filter OnlineTreeControl SimpleGraph
open scoped ENNReal BigOperators
noncomputable section
namespace AABRank
open Classical AABFluid
local instance (n : ℕ) : MeasurableSpace (Option (Fin n)) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

abbrev RankInput (n : ℕ) := ℕ × ((CompleteEdge n → Bool × (ℕ × ℝ)) × (VirtualPartition n × ℝ))
def RankDecision (n : ℕ) := (e : CompleteEdge n) → RankInput n → Bool

def rawFromRank {n : ℕ} (D : RankDecision n) : Decision n := fun e z =>
  D e (countBefore z.1 z.2.1, rawRankPast z.1 z.2.1, z.2.2)

def scheduleAt {k : ℕ} (s : Times k) (i : ℕ) : ℝ := if h : i<k then s ⟨i,h⟩ else 2

def reconstructPast {E : Type*} [Fintype E] (s : Times (Fintype.card E)) (p : RankPast E)
    : OfferSample E :=
  fun e => if (p e).1 then (scheduleAt s (p e).2.1, (p e).2.2) else (2,0)

def freezeSchedule {n : ℕ} (D : Decision n) (s : Times (Fintype.card (CompleteEdge n))) :
    RankDecision n := fun e z => D e (scheduleAt s z.1, reconstructPast s z.2.1,z.2.2)

theorem countBefore_measurable {E : Type*} [Fintype E] :
    Measurable (fun z : ℝ × OfferSample E => countBefore z.1 z.2) := by
  simp_rw [countBefore, Finset.card_filter]
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.ite
    (measurableSet_lt (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)) measurable_fst)
    measurable_const

theorem rawRankPast_measurable {E : Type*} [Fintype E] :
    Measurable (fun z : ℝ × OfferSample E => rawRankPast z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  let fst_i : ℝ × OfferSample E → ℝ := fun z => (z.2 i).1
  have ht : Measurable fst_i := measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have hw : Measurable (fun z : ℝ × OfferSample E => (z.2 i).2) :=
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
  have hh := countBefore_measurable.comp (ht.prodMk measurable_snd)
  exact (measurable_const.prodMk (hh.prodMk hw)).ite (measurableSet_lt ht measurable_fst) measurable_const

theorem rawFromRank_measurable {n : ℕ} {D : RankDecision n} (hD : ∀ e, Measurable (D e)) :
    ∀ e, Measurable (rawFromRank D e) := by
  intro e
  have hi := (measurable_fst : Measurable (Prod.fst : ℝ × (OfferSample (CompleteEdge n) ×
    (VirtualPartition n × ℝ)) → ℝ)).prodMk (measurable_fst.comp measurable_snd)
  exact (hD e).comp ((countBefore_measurable.comp hi).prodMk
    ((rawRankPast_measurable.comp hi).prodMk (measurable_snd.comp measurable_snd)))

theorem reconstructPast_exact {E : Type*} [Fintype E] (z : Encoded (Fintype.card E))
    (hs : StrictMono z.1.2) (i : Fin (Fintype.card E)) :
    reconstructPast z.1.2 (encodedRankPast z.1.1 z.2 i) =
      priorOffers (z.1.2 i) (decode E z) := by
  funext e
  unfold reconstructPast encodedRankPast priorOffers
  by_cases h : indexOf E z.1.1 e < i
  · rw [if_pos h, if_pos ((decode_clock_lt_iff z hs i e).mpr h)]
    simp only [if_true, scheduleAt, dif_pos (indexOf E z.1.1 e).isLt]
    rfl
  · simp [h,(decode_clock_lt_iff z hs i e).not.mpr h]

theorem rawFromRank_on_decoded {n : ℕ} (D : RankDecision n)
    (z : Encoded (Fintype.card (CompleteEdge n))) (hs : StrictMono z.1.2)
    (e : CompleteEdge n) (b : VirtualPartition n) (ht : (decode _ z e).1 ≤ 1) :
    rawFromRank D e ((decode _ z e).1,priorOffers (decode _ z e).1 (decode _ z),
        b,(decode _ z e).2) =
      D e ((indexOf _ z.1.1 e).val,encodedRankPast z.1.1 z.2 (indexOf _ z.1.1 e),b,z.2 (edgeCod _ e)) := by
  unfold rawFromRank
  change D e (countBefore (z.1.2 (indexOf _ z.1.1 e))
      (priorOffers (z.1.2 (indexOf _ z.1.1 e)) (decode _ z)),
    rawRankPast (z.1.2 (indexOf _ z.1.1 e)) (priorOffers (z.1.2 (indexOf _ z.1.1 e)) (decode _ z)),
    b,z.2 (edgeCod _ e)) = _
  have ht' : z.1.2 (indexOf _ z.1.1 e) ≤ 1 := ht
  rw [countBefore_prior _ le_rfl ht']
  rw [decode_countBefore z hs (indexOf _ z.1.1 e),
    rankPast_decode z hs (indexOf _ z.1.1 e) ht]

theorem freezeSchedule_on_decoded {n : ℕ} (D : Decision n)
    (z : Encoded (Fintype.card (CompleteEdge n))) (hs : StrictMono z.1.2)
    (e : CompleteEdge n) (b : VirtualPartition n) :
    freezeSchedule D z.1.2 e
        ((indexOf _ z.1.1 e).val,encodedRankPast z.1.1 z.2 (indexOf _ z.1.1 e),b,z.2 (edgeCod _ e)) =
      D e ((decode _ z e).1,priorOffers (decode _ z e).1 (decode _ z),b,(decode _ z e).2) := by
  unfold freezeSchedule
  rw [reconstructPast_exact z hs]
  simp [decode,decodeFin,scheduleAt,indexOf]
#print axioms rawFromRank_on_decoded
#print axioms freezeSchedule_on_decoded
end AABRank
