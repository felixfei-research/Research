import AABActualShadowProjection

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def shadowPaidAmount (D : Decision n) (u : OfferSample (CompleteEdge n)) (e : CompleteEdge n) : ℝ :=
  if shadowBought D u e then (u e).2 else 0

def shadowTotal (D : Decision n) (u : OfferSample (CompleteEdge n)) : ℝ :=
  ∑ e : CompleteEdge n, shadowPaidAmount D u e

def lateCheapOfferCount (h m : ℝ) (u : OfferSample (CompleteEdge n)) : ℝ :=
  ∑ e : CompleteEdge n, if h < (u e).1 ∧ (u e).2 ≤ m/n then 1 else 0

theorem sortedOfferEdges_nodup_actual (u : OfferSample (CompleteEdge n)) :
    (sortedOfferEdges u).Nodup :=
  (sortedOfferEdges_order u).imp (fun h he => by subst_vars; exact lt_irrefl _ h)

theorem forgotten_count_exact (h M : ℝ) (D : Decision n) (u : OfferSample (CompleteEdge n)) :
    (((shadowPurchasedList D u).filter fun e => !(shadowKept h M u e)).length:ℝ) =
      ∑ e : CompleteEdge n, if shadowBought D u e ∧ ¬(shadowKept h M u e = true) then 1 else 0 := by
  classical
  let L := (shadowPurchasedList D u).filter fun e => !(shadowKept h M u e)
  have hN : L.Nodup := ((sortedOfferEdges_nodup_actual u).filter _).filter _
  have he : L.toFinset = Finset.univ.filter (fun e => shadowBought D u e ∧ ¬(shadowKept h M u e = true)) := by
    ext e
    simp [L,shadowPurchasedList,List.mem_filter,mem_sortedOfferEdges,and_comm]
  rw [← Finset.sum_filter]
  change (L.length:ℝ) = _
  rw [← List.toFinset_card_of_nodup hN,he]
  simp

theorem projected_paid_not_exceed_full (K : ℕ) {h M : ℝ} (hMn : M ≤ n)
    (D : Decision n) (u : OfferSample (CompleteEdge n)) (ht : ∀ e, (u e).1 ≤ 1)
    (hw : ∀ e, 0 ≤ (u e).2) :
    genuinePaidTotal K M (projectSpanningDecision D) h u ≤ shadowTotal D u := by
  unfold genuinePaidTotal shadowTotal
  apply Finset.sum_le_sum
  intro e _
  unfold replayJump shadowPaidAmount
  split
  · unfold genuinePaidScore
    dsimp only
    split
    · unfold classAcceptedWeight
      split
      · rename_i hA
        have hp := hA.1
        have hpp : priorOffers (u e).1 (priorOffers (u e).1 u) = priorOffers (u e).1 u := by
          funext d
          by_cases h : (u d).1 < (u e).1
          · simp [priorOffers,h]
          · have hh : ¬ (2:ℝ) < (u e).1 := by linarith [ht e]
            simp [priorOffers,h,hh]
        have hA' := hA.2
        rw [hpp] at hA'
        have hd := (projectSpanningDecision_on_offer D u e _ (ht e)).mp hA' 
        have hb : shadowBought D u e := ⟨hp.trans (div_le_div_of_nonneg_right hMn (Nat.cast_nonneg n)),hd⟩
        simp [hb]
      · split <;> simp [hw e]
    · split <;> simp [hw e]
  · split <;> simp [hw e]

theorem forgotten_count_charge (h M m : ℝ) (hM : 0 < M) (hm : 0 < m) (hn : 0 < n)
    (D : Decision n) (u : OfferSample (CompleteEdge n)) (hw : ∀ e, 0 ≤ (u e).2) :
    (((shadowPurchasedList D u).filter fun e => !(shadowKept h M u e)).length:ℝ) / n ≤
      shadowTotal D u/M + shadowTotal D u/m + lateCheapOfferCount h m u/n := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let g (e : CompleteEdge n) := if shadowBought D u e ∧ ¬(shadowKept h M u e = true) then (1:ℝ) else 0
  let f (e : CompleteEdge n) := shadowPaidAmount D u e
  let r (e : CompleteEdge n) : ℝ := if h < (u e).1 ∧ (u e).2 ≤ m/n then 1 else 0
  have he (e : CompleteEdge n) : g e/n ≤ f e/M+f e/m+r e/n := by
    have hf : 0 ≤ f e := by unfold f shadowPaidAmount; split <;> simp [hw e]
    have hr : 0 ≤ r e := by unfold r; split <;> norm_num
    unfold g
    split
    · rename_i hb
      have hamt : f e = (u e).2 := by simp [f,shadowPaidAmount,hb.1]
      have hl : ¬((u e).1 ≤ h ∧ (u e).2 ≤ M/n) := by simpa [shadowKept] using hb.2
      by_cases ht : (u e).1 ≤ h
      · have hprice : M/n ≤ (u e).2 := (lt_of_not_ge (fun he => hl ⟨ht,he⟩)).le
        have hh : (1:ℝ)/n ≤ f e/M := by
          apply (le_div_iff₀ hM).mpr
          rwa [hamt,one_div,mul_comm,← div_eq_mul_inv]
        linarith only [hh,div_nonneg hf hm.le,div_nonneg hr hn'.le]
      · by_cases hw' : (u e).2 ≤ m/n
        · have hrr : r e = 1 := by simp [r,lt_of_not_ge ht,hw']
          rw [hrr]
          linarith only [div_nonneg hf hM.le,div_nonneg hf hm.le]
        · have hh : (1:ℝ)/n ≤ f e/m := by
            apply (le_div_iff₀ hm).mpr
            rw [hamt,one_div,mul_comm,← div_eq_mul_inv]
            exact (lt_of_not_ge hw').le
          linarith only [hh,div_nonneg hf hM.le,div_nonneg hr hn'.le]
    · simp only [zero_div]
      positivity
  rw [forgotten_count_exact]
  change (∑ e : CompleteEdge n,g e)/n ≤ (∑ e : CompleteEdge n,f e)/M +
      (∑ e : CompleteEdge n,f e)/m+(∑ e : CompleteEdge n,r e)/n
  simpa only [Finset.sum_add_distrib,Finset.sum_div] using (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => he e))

theorem genuine_shadow_pathwise_lower_comparison (K : ℕ) (hK : 1 ≤ K) {h M m A : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hn : 0 < n) (hMn : M ≤ n) (hA : 0 ≤ A)
    (D : Decision n) (u : OfferSample (CompleteEdge n)) (ht : ∀ e, (u e).1 ≤ 1)
    (hw : ∀ e, 0 ≤ (u e).2) (hspan : (selectedGraph n (shadowPurchasedList D u)).Connected) :
    originalGenuineAuxiliaryCost K M h A (projectSpanningDecision D) u ≤
      (1+A/M+A/m)*shadowTotal D u + A*lateCheapOfferCount h m u/n := by
  have hc := projected_actual_lower_terminal K hK (h:=h) hMn D u ht hspan
  have hc' : ((virtualComponentCount (inclusiveVirtualReplay K M (projectSpanningDecision D) h u):ℕ):ℝ)-1
      ≤ (((shadowPurchasedList D u).filter fun e => !(shadowKept h M u e)).length:ℝ) := by
    have h : ((virtualComponentCount (inclusiveVirtualReplay K M (projectSpanningDecision D) h u):ℕ):ℝ) ≤
       (((shadowPurchasedList D u).filter fun e => !(shadowKept h M u e)).length:ℝ)+1 := by exact_mod_cast hc
    linarith only [h]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hforgot := forgotten_count_charge h M m hM hm hn D u hw
  have hpen := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc' hn'.le) hA).trans
    (mul_le_mul_of_nonneg_left hforgot hA)
  have hPaid := projected_paid_not_exceed_full K (h:=h) hMn D u ht hw
  unfold originalGenuineAuxiliaryCost
  simp only [mul_div_assoc]
  calc
    _ ≤ shadowTotal D u+A*(shadowTotal D u/M+shadowTotal D u/m+lateCheapOfferCount h m u/n) :=
      add_le_add hPaid hpen
    _ = _ := by ring

#print axioms genuine_shadow_pathwise_lower_comparison
