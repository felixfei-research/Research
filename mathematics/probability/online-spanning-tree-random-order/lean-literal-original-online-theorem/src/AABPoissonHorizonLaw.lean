import AABPoissonHorizonOutcome
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1000000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def poissonStripePermute {n : ℕ} (p : UnboundedPoissonTape n)
    (σ : ∀ j, Equiv.Perm (Fin (p j).1)) : UnboundedPoissonTape n :=
  fun j => ⟨(p j).1,(p j).2 ∘ σ j⟩

theorem poissonTapeCount_index_permute {X : Type*} [MeasurableSpace X]
    (U : Set X) (s : PoissonRectangleSample X) (σ : Equiv.Perm (Fin s.1)) :
    poissonTapeCount U ⟨s.1,s.2 ∘ σ⟩ = poissonTapeCount U s := by
  unfold poissonTapeCount
  simp only [Finset.card_filter,Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if s.2 i∈U then 1 else 0)

theorem poissonStrictPastCounts_stripePermute {n : ℕ} (p : UnboundedPoissonTape n)
    (σ : ∀ j, Equiv.Perm (Fin (p j).1)) (t : ℝ) :
    poissonStrictPastCounts t (poissonStripePermute p σ) = poissonStrictPastCounts t p := by
  funext q
  exact poissonTapeCount_index_permute _ (p q.1) (σ q.1)

theorem unrestricted_stripePermute_outcomes {n : ℕ} (p : UnboundedPoissonTape n)
    (σ : ∀ j, Equiv.Perm (Fin (p j).1)) (h : ℝ) (A : PoissonCountCausalRule n) :
    unrestrictedSpend h A (poissonStripePermute p σ) = unrestrictedSpend h A p ∧
    unrestrictedNumber h A (poissonStripePermute p σ) = unrestrictedNumber h A p ∧
    unrestrictedGraph h A (poissonStripePermute p σ) = unrestrictedGraph h A p := by
  let q := poissonStripePermute p σ
  have hd (j : ℕ) (i : Fin (p j).1) :
      unrestrictedDecision h A q j i = unrestrictedDecision h A p j (σ j i) := by
    unfold unrestrictedDecision PoissonCountCausalRule.accepts
    dsimp only [q,poissonStripePermute,Function.comp_apply]
    rw [poissonStrictPastCounts_stripePermute]
  refine ⟨?_,?_,?_⟩
  · unfold unrestrictedSpend
    apply tsum_congr
    intro j
    change (∑ i : Fin (p j).1, if unrestrictedDecision h A q j i then
        ENNReal.ofReal (shiftedPoissonOffer j ((p j).2 (σ j i))).2.2 else 0) = _
    simp_rw [hd]
    exact Equiv.sum_comp (σ j) (fun i => if unrestrictedDecision h A p j i then
      ENNReal.ofReal (shiftedPoissonOffer j ((p j).2 i)).2.2 else 0)
  · unfold unrestrictedNumber
    apply tsum_congr
    intro j
    change (∑ i : Fin (p j).1, if unrestrictedDecision h A q j i then (1:ℝ≥0∞) else 0) = _
    simp_rw [hd]
    exact Equiv.sum_comp (σ j) (fun i => if unrestrictedDecision h A p j i then (1:ℝ≥0∞) else 0)
  · unfold unrestrictedGraph
    apply congrArg iSup
    funext j
    let G (i : Fin (p j).1) := if unrestrictedDecision h A p j i then
      AABRepair.singletonEdge ((p j).2 i).2.1.val.1 ((p j).2 i).2.1.val.2 else ⊥
    have E (i : Fin (p j).1) : (if unrestrictedDecision h A q j i then
      AABRepair.singletonEdge ((q j).2 i).2.1.val.1 ((q j).2 i).2.1.val.2 else ⊥) = G (σ j i) := by
      unfold G
      rw [hd]
      rfl
    change (⨆ i : Fin (p j).1, if unrestrictedDecision h A q j i then
      AABRepair.singletonEdge ((q j).2 i).2.1.val.1 ((q j).2 i).2.1.val.2 else ⊥) = ⨆ i,G i
    simp_rw [E]
    exact (σ j).iSup_comp (g:=G)

def poissonDecodeHistory {n : ℕ} {code : CheapPhysicalOffer n → ℕ → Bool}
    (hc : Measurable code) (D : (FiniteBoolQuery → ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (H : PoissonHistoryQuery n → ℕ) : UnboundedPoissonTape n :=
  fun j => D (fun a => H (j,⟨finiteBoolQuerySet code a,finiteBoolQuerySet_measurable hc a⟩))

theorem poissonDecodeHistory_measurable {n : ℕ} {code : CheapPhysicalOffer n → ℕ → Bool}
    (hc : Measurable code) {D : (FiniteBoolQuery → ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)}
    (hd : Measurable D) :
    Measurable (poissonDecodeHistory hc D) :=
  measurable_pi_lambda _ fun j => hd.comp (measurable_pi_lambda _ fun a =>
    measurable_pi_apply ((j,⟨finiteBoolQuerySet code a,finiteBoolQuerySet_measurable hc a⟩) : PoissonHistoryQuery n))

theorem poissonDecodeHistory_normalized_exact {n : ℕ} (p : UnboundedPoissonTape n)
    (ht : ∀ j (i : Fin (p j).1), ((p j).2 i).1<1)
    (hi : ∀ j, Injective (Prod.fst ∘ (p j).2))
    {code : CheapPhysicalOffer n → ℕ → Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery → ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s) :
    poissonDecodeHistory hc D (poissonStrictPastCounts 1 p) =
      poissonStripePermute p (fun j => Tuple.sort (Prod.fst ∘ (p j).2)) := by
  funext j
  unfold poissonDecodeHistory poissonStripePermute
  rw [show (fun (a : FiniteBoolQuery) => poissonStrictPastCounts 1 p
      (j,⟨finiteBoolQuerySet code a,finiteBoolQuerySet_measurable hc a⟩)) =
      tapeCountCode code (p j) by
    funext a
    unfold poissonStrictPastCounts tapeCountCode poissonTapeCount
    congr 1
    ext i
    simp [ht j i]]
  exact decoded_count_code_matches_sorted_tape hD (p j) (hi j)

theorem poissonDecodeHistory_scaled_exact {n : ℕ} {h : ℝ} (hh : 0<h) (p : UnboundedPoissonTape n)
    (hi : Injective (fun i : HorizonSourceIndex p => ((p i.1).2 i.2).1))
    {code : CheapPhysicalOffer n → ℕ → Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery → ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s) :
    let T := horizonReencodedTape h p
    poissonDecodeHistory hc D (horizonReindexHistory h (poissonStrictPastCounts h p)) =
      poissonStripePermute T (fun j => Tuple.sort (Prod.fst ∘ (T j).2)) := by
  dsimp only
  funext j
  unfold poissonDecodeHistory poissonStripePermute
  have E : (fun (a : FiniteBoolQuery) => horizonReindexHistory h (poissonStrictPastCounts h p)
    (j,⟨finiteBoolQuerySet code a,finiteBoolQuerySet_measurable hc a⟩)) =
      tapeCountCode code (horizonReencodedTape h p j) := by
    funext a
    exact (horizonReencodedTape_fullCounts h p
      (j,⟨finiteBoolQuerySet code a,finiteBoolQuerySet_measurable hc a⟩)).symm
  rw [E]
  apply decoded_count_code_matches_sorted_tape hD
  intro i k H
  let T := horizonReencodedTape h p
  have E (u : Fin (T j).1) : ((T j).2 u).1 =
      h⁻¹ * (horizonSourceOffer p (horizonUnindex h p ⟨j,u⟩).val).1 :=
    congrArg (Prod.fst : CheapPhysicalOffer n → ℝ) (horizonUnindex_offer_exact h p ⟨j,u⟩)
  have eq : (horizonUnindex h p ⟨j,i⟩).val=(horizonUnindex h p ⟨j,k⟩).val := by
    apply hi
    exact mul_left_cancel₀ (inv_ne_zero hh.ne') ((E i).symm.trans (H.trans (E k)))
  let a := (Fintype.equivFin (HorizonStripeIndex h p j)).symm i
  let b := (Fintype.equivFin (HorizonStripeIndex h p j)).symm k
  have Hmap : Injective (fun u : HorizonStripeIndex h p j =>
      (⟨u.1.val,u.2.val⟩ : HorizonSourceIndex p)) := by
    rintro ⟨u,iu⟩ ⟨v,iv⟩ e
    have ev : u=v := Fin.ext (congrArg Sigma.fst e)
    subst v
    have ei : iu=iv := Subtype.ext (eq_of_heq (Sigma.mk.inj e).2)
    subst iv
    rfl
  exact (Fintype.equivFin _).symm.injective (show a=b from Hmap eq)

#print axioms unrestricted_stripePermute_outcomes
#print axioms poissonDecodeHistory_scaled_exact
end AABFluid
