import AABPoissonHorizonScale
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 900000

theorem horizon_scaled_decisions_agree {n : ℕ} {h : ℝ} (hh : 0<h)
    (A : PoissonCountCausalRule n) (p : UnboundedPoissonTape n)
    (i : HorizonSourceIndex (horizonReencodedTape h p)) :
    unrestrictedDecision 1 A (horizonReencodedTape h p) i.1 i.2 =
      unrestrictedDecision h (horizonScaledRule h A) p (horizonUnindex h p i).1.1
        (horizonUnindex h p i).1.2 := by
  let a := horizonUnindex h p i
  have ht : (horizonSourceOffer p a.val).1 < h := a.property
  have h1 : (horizonSourceOffer (horizonReencodedTape h p) i).1<1 := by
    rw [horizonUnindex_offer_exact]
    change h⁻¹*(horizonSourceOffer p a.val).1<1
    rw [inv_mul_eq_div,div_lt_iff₀ hh,one_mul]
    exact ht
  change (decide ((horizonSourceOffer (horizonReencodedTape h p) i).1<1) &&
    A.accepts (horizonSourceOffer (horizonReencodedTape h p) i) (horizonReencodedTape h p)) =
    (decide ((horizonSourceOffer p a.val).1<h) && (horizonScaledRule h A).accepts (horizonSourceOffer p a.val) p)
  rw [decide_eq_true h1,decide_eq_true ht,horizonUnindex_offer_exact,
    horizonScaledRule_accepts_exact hh A p (horizonSourceOffer p a.val) ht.le]

private theorem horizon_tsum_transport {n : ℕ} {h : ℝ} (hh : 0<h)
    (A : PoissonCountCausalRule n) (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1), 0<((p j).2 i).2.2)
    (w : CheapPhysicalOffer n → ℝ≥0∞) :
    (∑' i : HorizonSourceIndex (horizonReencodedTape h p),
      if unrestrictedDecision 1 A (horizonReencodedTape h p) i.1 i.2 then
        w (horizonSourceOffer (horizonReencodedTape h p) i) else 0) =
    ∑' i : HorizonSourceIndex p,
      if unrestrictedDecision h (horizonScaledRule h A) p i.1 i.2 then w (horizonScaleOffer h (horizonSourceOffer p i))
      else 0 := by
  let e := Equiv.ofBijective (horizonUnindex h p) (horizonUnindex_bijective hh p hp)
  let f (i : HorizonSourceIndex p) :=
    if unrestrictedDecision h (horizonScaledRule h A) p i.1 i.2 then
      w (horizonScaleOffer h (horizonSourceOffer p i)) else 0
  calc
    _ = ∑' i : HorizonSourceIndex (horizonReencodedTape h p), f (e i).val := by
      apply tsum_congr
      intro i
      unfold f
      change _ = if unrestrictedDecision h (horizonScaledRule h A) p (horizonUnindex h p i).1.1
        (horizonUnindex h p i).1.2 then _ else 0
      rw [horizon_scaled_decisions_agree hh A p i,horizonUnindex_offer_exact]
      rfl
    _ = ∑' i : {a : HorizonSourceIndex p // (horizonSourceOffer p a).1<h},f i.val :=
      e.tsum_eq (fun i : {a : HorizonSourceIndex p // (horizonSourceOffer p a).1<h} => f i.val)
    _ = _ := by
      apply tsum_subtype_eq_of_support_subset
      intro i hi
      by_contra H
      have hf : f i = 0 := by
        unfold f
        have hn : ¬ (horizonSourceOffer p i).1<h := H
        have H0 : unrestrictedDecision h (horizonScaledRule h A) p i.1 i.2 = false := by
          change (decide ((horizonSourceOffer p i).1<h) && _) = false
          simp [hn]
        simp [H0]
      exact hi hf

theorem horizon_spend_and_number_transport {n : ℕ} {h : ℝ} (hh : 0<h)
    (A : PoissonCountCausalRule n) (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1), 0<((p j).2 i).2.2) :
    unrestrictedSpend 1 A (horizonReencodedTape h p) =
      ENNReal.ofReal h * unrestrictedSpend h (horizonScaledRule h A) p ∧
    unrestrictedNumber 1 A (horizonReencodedTape h p) =
      unrestrictedNumber h (horizonScaledRule h A) p := by
  have H (t : ℝ) (B : PoissonCountCausalRule n) (q : UnboundedPoissonTape n)
      (w : CheapPhysicalOffer n → ℝ≥0∞) :
      (∑' i : HorizonSourceIndex q,
        if unrestrictedDecision t B q i.1 i.2 then w (horizonSourceOffer q i) else 0) =
      ∑' j : ℕ, ∑ i : Fin (q j).1, if unrestrictedDecision t B q j i then
        w (shiftedPoissonOffer j ((q j).2 i)) else 0 := by
    rw [ENNReal.tsum_sigma']
    simp_rw [tsum_fintype]
    rfl
  constructor
  · have E := horizon_tsum_transport hh A p hp (fun z => ENNReal.ofReal z.2.2)
    rw [H 1 A (horizonReencodedTape h p) (fun z => ENNReal.ofReal z.2.2),
      H h (horizonScaledRule h A) p (fun z => ENNReal.ofReal (horizonScaleOffer h z).2.2)] at E
    unfold unrestrictedSpend
    rw [E]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (if unrestrictedDecision h (horizonScaledRule h A) p j i then
      ENNReal.ofReal (h*(horizonSourceOffer p ⟨j,i⟩).2.2) else 0) =
      ENNReal.ofReal h * (if unrestrictedDecision h (horizonScaledRule h A) p j i then
        ENNReal.ofReal (horizonSourceOffer p ⟨j,i⟩).2.2 else 0)
    split_ifs
    · exact ENNReal.ofReal_mul hh.le
    · simp
  · have E := horizon_tsum_transport hh A p hp (fun _ => 1)
    rw [H 1 A (horizonReencodedTape h p) (fun _ => 1),
      H h (horizonScaledRule h A) p (fun _ => 1)] at E
    exact E

theorem horizon_graph_transport {n : ℕ} {h : ℝ} (hh : 0<h)
    (A : PoissonCountCausalRule n) (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1), 0<((p j).2 i).2.2) :
    unrestrictedGraph 1 A (horizonReencodedTape h p) =
      unrestrictedGraph h (horizonScaledRule h A) p := by
  let T := horizonReencodedTape h p
  let e := Equiv.ofBijective (horizonUnindex h p) (horizonUnindex_bijective hh p hp)
  let S (q : UnboundedPoissonTape n) (i : HorizonSourceIndex q) : SimpleGraph (Fin n) :=
    singletonEdge (horizonSourceOffer q i).2.1.val.1 (horizonSourceOffer q i).2.1.val.2
  let F (i : HorizonSourceIndex p) := if unrestrictedDecision h (horizonScaledRule h A) p i.1 i.2 then S p i else ⊥
  have E (i : HorizonSourceIndex T) :
      (if unrestrictedDecision 1 A T i.1 i.2 then S T i else ⊥) = F (e i).val := by
    change (if unrestrictedDecision 1 A T i.1 i.2 then S T i else ⊥) = F (horizonUnindex h p i).val
    unfold F S
    rw [horizon_scaled_decisions_agree hh A p i,horizonUnindex_offer_exact]
    rfl
  unfold unrestrictedGraph
  rw [iSup_sigma',iSup_sigma']
  change (⨆ i : HorizonSourceIndex T,if unrestrictedDecision 1 A T i.1 i.2 then S T i else ⊥) = ⨆ i,F i
  simp_rw [E]
  rw [e.iSup_comp (g:=fun i : {a : HorizonSourceIndex p // (horizonSourceOffer p a).1<h} => F i.val)]
  apply le_antisymm
  · exact iSup_le fun i => le_iSup F i.val
  · apply iSup_le
    intro i
    by_cases H : (horizonSourceOffer p i).1 < h
    · exact le_iSup (fun i : {a : HorizonSourceIndex p // (horizonSourceOffer p a).1<h} => F i.val) ⟨i,H⟩
    · have hf : F i = ⊥ := by
        unfold F
        have H0 : unrestrictedDecision h (horizonScaledRule h A) p i.1 i.2 = false := by
          change (decide ((horizonSourceOffer p i).1<h) && _) = false
          simp [H]
        simp [H0]
      rw [hf]
      exact bot_le

local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤

def unrestrictedWeighted {n : ℕ} (h : ℝ) (A : PoissonCountCausalRule n)
    (w : CheapPhysicalOffer n → ℝ≥0∞) (p : UnboundedPoissonTape n) : ℝ≥0∞ :=
  ∑' j, ∑ i : Fin (p j).1, if unrestrictedDecision h A p j i then
    w (shiftedPoissonOffer j ((p j).2 i)) else 0

theorem unrestrictedWeighted_measurable {n : ℕ} (hn : 2≤n) (h : ℝ) (A : PoissonCountCausalRule n)
    (w : CheapPhysicalOffer n → ℝ≥0∞) (hw : Measurable w) :
    Measurable (unrestrictedWeighted h A w) := by
  unfold unrestrictedWeighted
  apply Measurable.ennreal_tsum
  intro j
  let D (k : ℕ) (p : UnboundedPoissonTape n) (v : Fin k → CheapPhysicalOffer n) :=
    ∑ i : Fin k, let z := shiftedPoissonOffer j (v i)
      if (decide (z.1 < h) && A.accepts z p) then w z else 0
  have hD (k : ℕ) : Measurable (fun q : (Fin k → CheapPhysicalOffer n) × UnboundedPoissonTape n =>
    D k q.2 q.1) := by
    unfold D
    apply Finset.measurable_sum
    intro i _
    let z (q : (Fin k → CheapPhysicalOffer n) × UnboundedPoissonTape n) :=
      shiftedPoissonOffer j (q.1 i)
    have hz : Measurable z := (shiftedPoissonOffer_measurable_local j).comp
      ((measurable_pi_apply i).comp measurable_fst)
    change Measurable (fun q => if (decide ((z q).1 < h) && A.accepts (z q) q.2) then
      w (z q) else 0)
    have hs : MeasurableSet {q | (z q).1 < h ∧ A.accepts (z q) q.2 = true} :=
      (measurableSet_Iio.preimage (measurable_fst.comp hz)).inter
        (measurableSet_singleton true |>.preimage
          (A.accepts_measurable.comp (hz.prodMk measurable_snd)))
    simpa only [Bool.and_eq_true, decide_eq_true_eq,Set.mem_setOf_eq] using
      ((hw.comp hz).piecewise hs
        (measurable_const : Measurable (fun _ => (0:ℝ≥0∞))))
  let e : CompleteEdge n := Classical.choice (Fintype.card_pos_iff.mp (completeEdge_card_pos hn))
  let sz (q : PoissonRectangleSample (CheapPhysicalOffer n)) := q.1
  have hsz : Measurable sz := by
    intro U _
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet ((fun _ : Fin k→CheapPhysicalOffer n => k) ⁻¹' U)
    exact measurable_const (by assumption)
  let W (k : ℕ) (q : PoissonRectangleSample (CheapPhysicalOffer n)) : Fin k→CheapPhysicalOffer n :=
    if h : q.1=k then h ▸ q.2 else fun _ => (0,e,0)
  have hW (k : ℕ) : Measurable (W k) := by
    intro U hU
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro l
    change MeasurableSet ((fun v : Fin l→CheapPhysicalOffer n => W k ⟨l,v⟩) ⁻¹' U)
    by_cases H : l=k
    · subst l
      simpa [W] using hU
    · simpa [W,H] using (measurable_const (a:=fun _ : Fin k => (0,e,0)) hU :
        MeasurableSet ((fun _ : Fin l→CheapPhysicalOffer n => fun _ : Fin k => (0,e,0)) ⁻¹' U))
  have hm : Measurable (fun p : UnboundedPoissonTape n =>
      D (sz (p j)) p (W (sz (p j)) (p j))) :=
    poisson_measurable_finite_choice (fun p : UnboundedPoissonTape n => sz (p j))
      (fun k => (measurableSet_singleton k).preimage (hsz.comp (measurable_pi_apply j)))
      (fun k p => D k p (W k (p j)))
      (fun k => (hD k).comp (((hW k).comp (measurable_pi_apply j)).prodMk measurable_id))
  convert hm using 1
  funext p
  simp [D,sz,W,unrestrictedDecision]

theorem unrestrictedNumber_measurable {n : ℕ} (hn : 2≤n) (h : ℝ)
    (A : PoissonCountCausalRule n) : Measurable (unrestrictedNumber h A) :=
  unrestrictedWeighted_measurable hn h A (fun _ => 1) measurable_const

theorem unrestrictedGraph_adj_measurable {n : ℕ} (hn : 2≤n) (h : ℝ)
    (A : PoissonCountCausalRule n) (u v : Fin n) :
    MeasurableSet {p | (unrestrictedGraph h A p).Adj u v} := by
  let S (z : CheapPhysicalOffer n) : Prop := (singletonEdge z.2.1.val.1 z.2.1.val.2).Adj u v
  let w (z : CheapPhysicalOffer n) : ℝ≥0∞ := if S z then 1 else 0
  have hw : Measurable w :=
    ((measurable_of_finite _ : Measurable (fun e : CompleteEdge n =>
      if (singletonEdge e.val.1 e.val.2).Adj u v then (1:ℝ≥0∞) else 0)).comp
        (measurable_fst.comp measurable_snd))
  have he : {p | (unrestrictedGraph h A p).Adj u v} =
      {p | 0 < unrestrictedWeighted h A w p} := by
    ext p
    unfold unrestrictedGraph unrestrictedWeighted
    simp only [Set.mem_setOf_eq,SimpleGraph.iSup_adj]
    rw [pos_iff_ne_zero,Ne,ENNReal.tsum_eq_zero,not_forall]
    simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le _), not_forall,
      Finset.mem_univ,true_implies]
    apply exists_congr
    intro j
    apply exists_congr
    intro i
    cases H : unrestrictedDecision h A p j i <;> simp [H,w,S,shiftedPoissonOffer]
  rw [he]
  exact measurableSet_lt measurable_const (unrestrictedWeighted_measurable hn h A w hw)

attribute [local irreducible] unrestrictedGraph

theorem unrestrictedGraph_measurable {n : ℕ} (hn : 2≤n) (h : ℝ)
    (A : PoissonCountCausalRule n) : Measurable (unrestrictedGraph h A) := by
  apply measurable_to_countable'
  intro G
  have E : (unrestrictedGraph h A) ⁻¹' {G} = ⋂ u : Fin n, ⋂ v : Fin n,
      {p | (unrestrictedGraph h A p).Adj u v ↔ G.Adj u v} := by
    ext p
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_iInter,Set.mem_setOf_eq]
    exact ⟨fun h u v => h ▸ Iff.rfl,fun h => SimpleGraph.ext (funext fun u => funext fun v => propext (h u v))⟩
  rw [E]
  apply MeasurableSet.iInter
  intro u
  apply MeasurableSet.iInter
  intro v
  by_cases H : G.Adj u v
  · simpa [H] using unrestrictedGraph_adj_measurable hn h A u v
  · rw [show {p | (unrestrictedGraph h A p).Adj u v ↔ G.Adj u v} =
       {p | (unrestrictedGraph h A p).Adj u v}ᶜ by ext p; simp [H]]
    exact (unrestrictedGraph_adj_measurable hn h A u v).compl

#print axioms unrestrictedGraph_measurable
#print axioms unrestrictedNumber_measurable
#print axioms horizon_spend_and_number_transport
#print axioms horizon_graph_transport
end AABFluid
