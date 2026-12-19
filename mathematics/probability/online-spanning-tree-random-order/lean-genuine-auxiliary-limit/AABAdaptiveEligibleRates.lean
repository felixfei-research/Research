import AABCutCardinality

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1800000

variable {B : Type*}

def blockFiber {n : ℕ} (b : Fin n → B) (x : Fin n) : Finset (Fin n) :=
  univ.filter (fun y => b x = b y)

def forbiddenWithin {n : ℕ} (b : Fin n → B) (U : Finset (Fin n)) : Finset (CompleteEdge n) :=
  (cutEdges U U).filter (fun e => b e.val.1 = b e.val.2)

def eligibleWithin {n : ℕ} (b : Fin n → B) (U : Finset (Fin n)) : Finset (CompleteEdge n) :=
  (cutEdges U U).filter (fun e => b e.val.1 ≠ b e.val.2)

theorem forbiddenWithin_card_le {n K : ℕ} (b : Fin n → B) (U : Finset (Fin n))
    (hK : ∀ x ∈ U, (blockFiber b x).card ≤ K) :
    (forbiddenWithin b U).card ≤ U.card*K := by
  let f (e : {e // e ∈ forbiddenWithin b U}) : Σ x : U, blockFiber b x.val :=
    let E := e.val.val
    let h := Finset.mem_filter.mp e.prop
    let hU := (mem_cutEdges U U e.val).mp h.1
    ⟨⟨E.1,(hU.elim id id).1⟩,⟨E.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩⟩⟩
  have hf : Function.Injective f := by
    intro e d h
    have ha : e.val.val.1 = d.val.val.1 :=
      congrArg (fun p : Σ x : U, blockFiber b x.val => p.1.val) h
    have hb : e.val.val.2 = d.val.val.2 :=
      congrArg (fun p : Σ x : U, blockFiber b x.val => p.2.val) h
    exact Subtype.ext (Subtype.ext (Prod.ext ha hb))
  have he := Fintype.card_le_of_injective f hf
  have hr : Fintype.card (Σ x : U, blockFiber b x.val) ≤ U.card*K := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
    simpa using (Finset.sum_le_sum (s:=univ) (f:=fun x : U => (blockFiber b x.val).card)
      (g:=fun _ => K) (fun x _ => hK _ x.prop))
  exact (by simpa only [Fintype.card_coe] using he : (forbiddenWithin b U).card ≤ _).trans hr

theorem unseenCount_nonneg {E : Type*} (t : ℝ) (L : Finset E) (u : OfferSample E) :
    0 ≤ unseenCount t L u :=
  Finset.sum_nonneg (fun e _ => by unfold unseenIndicator; split <;> norm_num)

theorem unseenCount_le_card {E : Type*} (t : ℝ) (L : Finset E) (u : OfferSample E) :
    unseenCount t L u ≤ L.card := by
  have h : ∀ e ∈ L, unseenIndicator t e u ≤ 1 := by
    intro e _
    unfold unseenIndicator
    split <;> norm_num
  simpa [unseenCount] using Finset.sum_le_sum h

theorem unseenCount_eligible_split {n : ℕ} (b : Fin n → B) (U : Finset (Fin n))
    (t : ℝ) (u : OfferSample (CompleteEdge n)) :
    unseenCount t (cutEdges U U) u =
      unseenCount t (eligibleWithin b U) u + unseenCount t (forbiddenWithin b U) u := by
  unfold unseenCount forbiddenWithin eligibleWithin
  classical
  rw [← Finset.sum_union]
  · congr 1
    ext e
    simp only [Finset.mem_union,Finset.mem_filter]
    tauto
  · apply Finset.disjoint_left.mpr
    intro e he hf
    exact (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2

theorem actual_diagonal_prescaled_rate_error {n K : ℕ}
    (b : Fin n → B) (U : Finset (Fin n)) (hK : ∀ x ∈ U, (blockFiber b x).card ≤ K)
    (u : OfferSample (CompleteEdge n)) {t Δ : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hc : |unseenCount t (cutEdges U U) u - (1-t)*(cutEdges U U).card| ≤ Δ) :
    |unseenCount t (eligibleWithin b U) u - (1-t)*((U.card : ℝ)^2/2)| ≤
      Δ + U.card*(K+1/2) := by
  have hbad : unseenCount t (forbiddenWithin b U) u ≤ (U.card:ℝ)*K :=
    (unseenCount_le_card ..).trans (by exact_mod_cast forbiddenWithin_card_le b U hK)
  have hbad0 := unseenCount_nonneg t (forbiddenWithin b U) u
  have he := unseenCount_eligible_split b U t u
  have hC : (2:ℝ)*(cutEdges U U).card = (U.card:ℝ)^2-U.card := by
    have hn : U.card ≤ U.card*U.card := by
      by_cases h : U.card = 0
      · simp [h]
      · exact Nat.le_mul_of_pos_right U.card (Nat.pos_of_ne_zero h)
    have hn' : 2*(cutEdges U U).card + U.card = U.card*U.card := by
      rw [cutEdges_internal_double_card,Nat.sub_add_cancel hn]
    have hh : (2:ℝ)*(cutEdges U U).card + U.card = (U.card:ℝ)^2 := by
      rw [pow_two]
      exact_mod_cast hn'
    linarith
  have htC : 0 ≤ (1-t)*(U.card:ℝ)/2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (Nat.cast_nonneg _)) (by norm_num)
  have htC' : (1-t)*(U.card:ℝ)/2 ≤ (U.card:ℝ)/2 :=
    div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [ht.1])) (by norm_num)
  have hCa := congrArg (fun x : ℝ => (1-t)*x) hC
  dsimp only at hCa
  rw [abs_le] at hc ⊢
  constructor <;> nlinarith only [hc.1,hc.2,he,hbad,hbad0,hCa,htC,htC']

#print axioms forbiddenWithin_card_le
#print axioms actual_diagonal_prescaled_rate_error
end AABFluid
