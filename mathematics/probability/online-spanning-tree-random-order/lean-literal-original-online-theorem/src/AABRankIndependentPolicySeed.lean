import AABRankMain
import AABPoissonOrderedRuleMeasurable

open MeasureTheory ProbabilityTheory Set Function Finset Filter OnlineTreeControl SimpleGraph
open scoped ENNReal BigOperators Topology
noncomputable section
namespace AABRank
open Classical AABFluid
set_option maxHeartbeats 1300000
local instance (n : ℕ) : MeasurableSpace (Option (Fin n)) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

structure IndependentRankRule (S : Type*) [MeasurableSpace S] (n : ℕ) where
  decide : (e : CompleteEdge n) → S × RankInput n → Bool
  measurable_decide : ∀ e, Measurable (decide e)

def IndependentRankRule.sectionRule {S : Type*} [MeasurableSpace S] {n : ℕ}
    (R : IndependentRankRule S n) (s : S) : RankDecision n :=
  fun e p => R.decide e (s,p)

theorem independentRankRule_section_measurable {S : Type*} [MeasurableSpace S] {n : ℕ}
    (R : IndependentRankRule S n) (s : S) (e : CompleteEdge n) :
    Measurable (R.sectionRule s e) :=
  (R.measurable_decide e).comp (measurable_const.prodMk measurable_id)

abbrev RawInput (n : ℕ) :=
  ℝ × (OfferSample (CompleteEdge n) × (VirtualPartition n × ℝ))

theorem independentRankRule_raw_joint_measurable {S : Type*} [MeasurableSpace S] {n : ℕ}
    (R : IndependentRankRule S n) (e : CompleteEdge n) :
    Measurable (fun q : S × RawInput n => rawFromRank (R.sectionRule q.1) e q.2) := by
  let X := S × RawInput n
  have ht : Measurable (fun x : X => (x.2.1,x.2.2.1)) :=
    (measurable_fst.comp measurable_snd).prodMk ((measurable_fst.comp measurable_snd).comp measurable_snd)
  have hb : Measurable (fun x : X => x.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact (R.measurable_decide e).comp (measurable_fst.prodMk
    ((countBefore_measurable.comp ht).prodMk ((rawRankPast_measurable.comp ht).prodMk hb)))

theorem independentRankRule_offer_step_measurable {S : Type*} [MeasurableSpace S] {n : ℕ}
    (R : IndependentRankRule S n) (K : ℕ) (M : ℝ) (e : CompleteEdge n) :
    Measurable (fun q : (S × (ℝ × OfferSample (CompleteEdge n))) × VirtualPartition n =>
      virtualOfferStep K M (rawFromRank (R.sectionRule q.1.1)) q.1.2.1 q.1.2.2 q.2 e) := by
  let Z := (S × (ℝ × OfferSample (CompleteEdge n))) × VirtualPartition n
  let u (z : Z) := z.1.2.2
  let t (z : Z) := z.1.2.1
  let b (z : Z) := z.2
  let s (z : Z) := z.1.1
  have hu : Measurable u := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hT : Measurable (fun z : Z => (u z e).1) := measurable_fst.comp ((measurable_pi_apply e).comp hu)
  have ht : Measurable t := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hw : Measurable (fun z : Z => (u z e).2) := measurable_snd.comp ((measurable_pi_apply e).comp hu)
  have hp : Measurable (fun z : Z => priorOffers (u z e).1 (u z)) :=
    priorOffers_joint_measurable.comp (hT.prodMk hu)
  have hs : Measurable s := measurable_fst.comp measurable_fst
  have hD : Measurable (fun z : Z =>
      rawFromRank (R.sectionRule (s z)) e ((u z e).1,priorOffers (u z e).1 (u z),b z,(u z e).2)) :=
    (independentRankRule_raw_joint_measurable R e).comp
      (hs.prodMk (hT.prodMk (hp.prodMk (measurable_snd.prodMk hw))))
  have H : MeasurableSet {z : Z | (u z e).1 < t z ∧ (u z e).2 ≤ M/n ∧
       rawFromRank (R.sectionRule (s z)) e ((u z e).1,priorOffers (u z e).1 (u z),b z,(u z e).2)=true} :=
    (measurableSet_lt hT ht).inter ((measurableSet_le hw measurable_const).inter
      ((measurableSet_singleton true).preimage hD))
  have hG : Measurable (fun b : VirtualPartition n => virtualMerge b K (b e.val.1) (b e.val.2)) :=
    measurable_of_finite _
  exact (hG.comp measurable_snd).piecewise H measurable_snd

theorem independentRankRule_fixed_replay_measurable {S : Type*} [MeasurableSpace S] {n : ℕ}
    (R : IndependentRankRule S n) (K : ℕ) (M : ℝ) (L : List (CompleteEdge n)) :
    Measurable (fun q : S × (ℝ × OfferSample (CompleteEdge n)) =>
      fixedVirtualReplay K M (rawFromRank (R.sectionRule q.1)) L q.2.1 q.2.2) := by
  let Z := S × (ℝ × OfferSample (CompleteEdge n))
  have H (b : Z → VirtualPartition n) (hb : Measurable b) :
      Measurable (fun q : Z => L.foldl
        (virtualOfferStep K M (rawFromRank (R.sectionRule q.1)) q.2.1 q.2.2) (b q)) := by
    induction L generalizing b with
    | nil => exact hb
    | cons e L ih =>
      exact ih _ ((independentRankRule_offer_step_measurable R K M e).comp (measurable_id.prodMk hb))
  exact H _ measurable_const

theorem independentRankRule_replay_measurable {S : Type*} [MeasurableSpace S] {n : ℕ}
    (R : IndependentRankRule S n) (K : ℕ) (M : ℝ) :
    Measurable (fun q : S × (ℝ × OfferSample (CompleteEdge n)) =>
      actualVirtualReplay K M (rawFromRank (R.sectionRule q.1)) q.2.1 q.2.2) := by
  let Z := S × (ℝ × OfferSample (CompleteEdge n))
  let select (q : Z) := offerPermutation q.2.2
  let F (p : Equiv.Perm (Fin (Nedge n))) (q : Z) :=
    fixedVirtualReplay K M (rawFromRank (R.sectionRule q.1))
      (List.ofFn (fun i => (edgeCod (CompleteEdge n)).symm (p i))) q.2.1 q.2.2
  have hS (p : Equiv.Perm (Fin (Nedge n))) : MeasurableSet {q : Z | select q=p} :=
    (offerOrder_chamber_measurable p).preimage (measurable_snd.comp measurable_snd)
  have hF (p : Equiv.Perm (Fin (Nedge n))) : Measurable (F p) :=
    independentRankRule_fixed_replay_measurable R K M _
  exact AABFluid.poisson_measurable_finite_choice select hS F hF


theorem independentRankRule_raw_buy_measurable {S : Type*} [MeasurableSpace S] {n : ℕ}
    (R : IndependentRankRule S n) (e : CompleteEdge n) :
    MeasurableSet {q : S × OfferSample (CompleteEdge n) |
      shadowBought (rawFromRank (R.sectionRule q.1)) q.2 e} := by
  let X := S × OfferSample (CompleteEdge n)
  let d (q : X) := rawFromRank (R.sectionRule q.1)
  let t (q : X) := (q.2 e).1
  let w (q : X) := (q.2 e).2
  let b (q : X) := actualVirtualReplay n n (d q) (t q) q.2
  have ht : Measurable t := measurable_fst.comp ((measurable_pi_apply e).comp measurable_snd)
  have hw : Measurable w := measurable_snd.comp ((measurable_pi_apply e).comp measurable_snd)
  have hp := priorOffers_joint_measurable.comp (ht.prodMk measurable_snd)
  have hb : Measurable b := (independentRankRule_replay_measurable R n n).comp
    (measurable_fst.prodMk (ht.prodMk measurable_snd))
  have hd : Measurable (fun q : X => (d q) e (t q,priorOffers (t q) q.2,b q,w q)) :=
    (independentRankRule_raw_joint_measurable R e).comp
      (measurable_fst.prodMk (ht.prodMk (hp.prodMk (hb.prodMk hw))))
  have hneq : MeasurableSet {q : X | b q e.val.1 ≠ b q e.val.2} :=
    hb ((Set.toFinite {z : VirtualPartition n | z e.val.1 ≠ z e.val.2}).measurableSet)
  exact (measurableSet_le hw measurable_const).inter
    (((measurableSet_singleton true).preimage hd).inter hneq)

theorem independentRankRule_connected_measurable {S : Type*} [MeasurableSpace S] {n : ℕ}
    (R : IndependentRankRule S n) :
    MeasurableSet {q : S × RankTape (Nedge n) | rankConnected (R.sectionRule q.1) q.2} := by
  let X := S × OfferSample (CompleteEdge n)
  let sel (q : X) := offerPermutation q.2
  let P := Equiv.Perm (Fin (Nedge n))
  let buy (q : X) (e : CompleteEdge n) := decide (shadowBought (rawFromRank (R.sectionRule q.1)) q.2 e)
  let F (p : P) (q : X) := decide ((selectedGraph n
    ((List.ofFn (fun i => (edgeCod (CompleteEdge n)).symm (p i))).filter (buy q))).Connected)
  have hS (p : P) : MeasurableSet {q : X | sel q=p} :=
    (offerOrder_chamber_measurable p).preimage measurable_snd
  have hF (p : P) : Measurable (F p) := by
    let G (v : CompleteEdge n → Bool) : Bool := decide ((selectedGraph n
      ((List.ofFn (fun i => (edgeCod (CompleteEdge n)).symm (p i))).filter v)).Connected)
    have hG : Measurable G := measurable_of_finite _
    exact hG.comp (measurable_pi_lambda _ fun e =>
      measurable_const.ite (independentRankRule_raw_buy_measurable R e) measurable_const)
  have hm := AABFluid.poisson_measurable_finite_choice sel hS F hF
  let C (q : S × RankTape (Nedge n)) : X := (q.1,canonicalRaw q.2)
  have hC : Measurable C := measurable_fst.prodMk ((canonicalRaw_measurable n).comp measurable_snd)
  have E : {q : S × RankTape (Nedge n) | rankConnected (R.sectionRule q.1) q.2} =
      (fun q => F (sel (C q)) (C q)) ⁻¹' {true} := by
    ext q
    simp [rankConnected,shadowPurchasedList,sortedOfferEdges,F,buy,sel,C]
  rw [E]
  exact (measurableSet_singleton true).preimage (hm.comp hC)

theorem independentRankRule_cost_measurable {S : Type*} [MeasurableSpace S] {n : ℕ}
    (R : IndependentRankRule S n) :
    Measurable (fun q : S × RankTape (Nedge n) => rankCost (R.sectionRule q.1) q.2) := by
  let X := S × OfferSample (CompleteEdge n)
  have hm : Measurable (fun q : X => shadowTotal (rawFromRank (R.sectionRule q.1)) q.2) := by
    unfold shadowTotal
    apply Finset.measurable_sum
    intro e _
    exact (measurable_snd.comp ((measurable_pi_apply e).comp measurable_snd)).piecewise
      (independentRankRule_raw_buy_measurable R e) measurable_const
  exact hm.comp (measurable_fst.prodMk ((canonicalRaw_measurable n).comp measurable_snd))

theorem rankTape_prices_unit {n : ℕ} :
    ∀ᵐ q ∂rankTapeLaw (Nedge n), ∀ e : CompleteEdge n,
      (canonicalRaw q e).2 ∈ Set.Icc (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro e
  have H : MeasurePreserving (fun q : RankTape (Nedge n) => q.2 (edgeCod _ e))
      (rankTapeLaw (Nedge n)) unitUniform :=
    (measurePreserving_eval (fun _ : Fin (Nedge n) => unitUniform) (edgeCod _ e)).comp
      (measurePreserving_snd (μ:=rankLaw (Nedge n)) (ν:=clockLaw (Nedge n)))
  exact H.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)

theorem independentRankRule_cost_integrable {S : Type*} [MeasurableSpace S] {n : ℕ}
    (ρ : Measure S) [IsProbabilityMeasure ρ] (R : IndependentRankRule S n) :
    Integrable (fun q : S × RankTape (Nedge n) => rankCost (R.sectionRule q.1) q.2)
      (ρ.prod (rankTapeLaw (Nedge n))) := by
  apply Integrable.of_bound (independentRankRule_cost_measurable R).aestronglyMeasurable (Nedge n)
  filter_upwards [(measurePreserving_snd (μ:=ρ) (ν:=rankTapeLaw (Nedge n))).quasiMeasurePreserving.ae
    (rankTape_prices_unit (n:=n))] with q hq
  unfold rankCost shadowTotal
  refine (norm_sum_le _ _).trans ?_
  have H (e : CompleteEdge n) : ‖shadowPaidAmount (rawFromRank (R.sectionRule q.1)) (canonicalRaw q.2) e‖ ≤ 1 := by
    unfold shadowPaidAmount
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (hq e).1]
      exact (hq e).2
    · norm_num
  exact (Finset.sum_le_sum fun e _ => H e).trans_eq (by simp)

def rankIndependentSeedCosts {S : Type*} [MeasurableSpace S] (ρ : Measure S) (n : ℕ) : Set ℝ :=
  {c | ∃ R : IndependentRankRule S n,
      (∀ᵐ q ∂ρ.prod (rankTapeLaw (Nedge n)), rankConnected (R.sectionRule q.1) q.2) ∧
      c = ∫ q, rankCost (R.sectionRule q.1) q.2 ∂ρ.prod (rankTapeLaw (Nedge n))}

def rankIndependentSeedValue {S : Type*} [MeasurableSpace S] (ρ : Measure S) (n : ℕ) : ℝ :=
  sInf (rankIndependentSeedCosts ρ n)

theorem independent_seed_preserves_rank_value {S : Type*} [MeasurableSpace S] (ρ : Measure S)
    [IsProbabilityMeasure ρ] (n : ℕ) : rankIndependentSeedValue ρ n=rankOnlyValue n := by
  let μ := rankTapeLaw (Nedge n)
  have hs : rankExpectedCosts n ⊆ rankIndependentSeedCosts ρ n := by
    rintro c ⟨R,hR,rfl⟩
    let V : IndependentRankRule S n := ⟨fun e q => R e q.2,fun e => (hR.1 e).comp measurable_snd⟩
    have H (s : S) : V.sectionRule s = R := rfl
    refine ⟨V,(Measure.ae_prod_iff_ae_ae (independentRankRule_connected_measurable V)).mpr ?_,?_⟩
    · exact ae_of_all _ fun s => by simpa only [H] using hR.2
    · rw [integral_prod _ (independentRankRule_cost_integrable ρ V)]
      simp only [H,integral_const,measureReal_univ_eq_one,one_smul]
  have hf (R : IndependentRankRule S n)
      (hR : ∀ᵐ q ∂ρ.prod μ,rankConnected (R.sectionRule q.1) q.2) :
      ∀ᵐ x ∂ρ, rankSpanningPolicy (R.sectionRule x) := by
    filter_upwards [(Measure.ae_prod_iff_ae_ae (independentRankRule_connected_measurable R)).mp hR]
      with x h
    exact ⟨independentRankRule_section_measurable R x,h⟩
  have hb := (trueSpanningExpectedCosts_bddBelow n).mono (rank_costs_subset n)
  by_cases he : (rankExpectedCosts n).Nonempty
  · have hbelow (c : ℝ) (hc : c∈rankIndependentSeedCosts ρ n) : rankOnlyValue n≤c := by
      obtain ⟨R,hR,rfl⟩ := hc
      have hi := independentRankRule_cost_integrable ρ R
      have he' : ∀ᵐ s ∂ρ, rankOnlyValue n ≤ ∫ r,rankCost (R.sectionRule s) r ∂μ :=
        (hf R hR).mono fun s hs => csInf_le hb ⟨R.sectionRule s,hs,rfl⟩
      have H := integral_mono_ae (integrable_const (μ:=ρ) (rankOnlyValue n)) hi.integral_prod_left he'
      rw [integral_prod _ hi]
      simpa using H
    have hb' : BddBelow (rankIndependentSeedCosts ρ n) := ⟨rankOnlyValue n,hbelow⟩
    exact le_antisymm (csInf_le_csInf hb' he hs) (le_csInf (he.mono hs) hbelow)
  · have hR : rankExpectedCosts n=∅ := Set.not_nonempty_iff_eq_empty.mp he
    have hS : rankIndependentSeedCosts ρ n=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨c,R,hR',_⟩
      obtain ⟨s,hs'⟩ := (hf R hR').exists
      exact he ⟨_,R.sectionRule s,hs',rfl⟩
    unfold rankIndependentSeedValue rankOnlyValue
    rw [hR,hS]

#print axioms independent_seed_preserves_rank_value
end AABRank
