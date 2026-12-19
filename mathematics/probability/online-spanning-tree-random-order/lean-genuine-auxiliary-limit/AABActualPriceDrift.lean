import AABActualPriceThreshold
import Mathlib.Algebra.Order.Chebyshev

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def genuinePaidScore (K : ℕ) (M : ℝ) (D : Decision n) : Replay (CompleteEdge n) :=
  fun e z =>
    let b := actualVirtualReplay K M D z.1 z.2.1
    if b e.val.1 ≠ b e.val.2 ∧ 0 ≤ z.2.2 then
      z.2.2 * classAcceptedWeight K M D z.2.1 z.1 e z.2.2
    else 0

theorem genuinePaidScore_bounds (K : ℕ) (M : ℝ) (D : Decision n) (hM : 0 ≤ M) :
    (∀ e z, ‖genuinePaidScore K M D e z‖ ≤ M/n) ∧
    (∀ e a u w, M/n < w → genuinePaidScore K M D e (a,u,w) = 0) := by
  have hM' : 0 ≤ M/(n:ℝ) := div_nonneg hM (Nat.cast_nonneg n)
  constructor
  · rintro e ⟨a,u,w⟩
    change ‖if actualVirtualReplay K M D a u e.val.1 ≠ actualVirtualReplay K M D a u e.val.2 ∧
      0 ≤ w then w*classAcceptedWeight K M D u a e w else 0‖ ≤ M/n
    split
    · rename_i h
      unfold classAcceptedWeight
      split
      · rename_i h'
        simpa [Real.norm_eq_abs,abs_of_nonneg h.2] using h'.1
      · simpa using hM'
    · simpa using hM'
  · intro e a u w hw
    simp [genuinePaidScore,classAcceptedWeight,not_le_of_gt hw]

theorem actual_class_cheapest_price (K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (s : Finset (CompleteEdge n)) (u : OfferSample (CompleteEdge n))
    (a : ℝ) (ha : a < 1) (hn : 0 < n) :
    normalizedUnseen n a s u * (classControl K M D s u a)^2/2 ≤
      (1-a)⁻¹ * ∑ e ∈ classUnseen s u a,
        ∫ w,w * classAcceptedWeight K M D u a e w ∂unitUniform := by
  let T := classUnseen s u a
  let f (e : CompleteEdge n) := ∫ w,classAcceptedWeight K M D u a e w ∂unitUniform
  let c (e : CompleteEdge n) := ∫ w,w*classAcceptedWeight K M D u a e w ∂unitUniform
  have hh (e : CompleteEdge n) : (f e)^2/2 ≤ c e :=
    unitUniform_cheapest_adaptive_mark _ (classAcceptedWeight_measurable K M D hD u a e)
      (fun w => by unfold classAcceptedWeight; split <;> norm_num)
      (fun w => by unfold classAcceptedWeight; split <;> norm_num)
  have hl : (∑ e ∈ T, f e)^2 ≤ T.card * (∑ e ∈ T,(f e)^2) := by
    exact sq_sum_le_card_mul_sum_sq (s:=T) (f:=f)
  have hcount : unseenCount a s u = (T.card : ℝ) := by
    unfold unseenCount unseenIndicator T classUnseen
    rw [← Finset.sum_filter]
    simp
  unfold normalizedUnseen classControl
  rw [hcount]
  change T.card / ((1-a)*(n:ℝ)^2) * ((n:ℝ)*(∑ e ∈ T,f e)/T.card)^2/2 ≤
    (1-a)⁻¹ * ∑ e ∈ T,c e
  by_cases h : T.card=0
  · have he := Finset.card_eq_zero.mp h
    simp [he]
  · have ht : 0 < (T.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hpos := sub_pos.mpr ha
    have hs := Finset.sum_le_sum (s:=T) (fun e _ => hh e)
    simp_rw [div_eq_mul_inv] at hs
    rw [← Finset.sum_mul] at hs
    have htarget : (∑ e ∈ T,f e)^2/(2*T.card) ≤ ∑ e ∈ T,c e := by
      apply (div_le_iff₀ (by positivity)).mpr
      apply hl.trans
      have hp := mul_le_mul_of_nonneg_left hs ht.le
      linarith
    calc
      _ = (1-a)⁻¹ * ((∑ e ∈ T,f e)^2/(2*T.card)) := by
        field_simp [hpos.ne',hn',ht.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left htarget (inv_nonneg.mpr hpos.le)

#print axioms actual_class_cheapest_price

theorem genuine_price_integral (K : ℕ) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) (ha : a ≤ 1) (e : CompleteEdge n) :
    (∫ w,genuinePaidScore K M D e (a,priorOffers a u,w) ∂unitUniform) =
    if actualVirtualReplay K M D a u e.val.1 ≠ actualVirtualReplay K M D a u e.val.2 then
      (∫ w,w*classAcceptedWeight K M D u a e w ∂unitUniform) else 0 := by
  let b := actualVirtualReplay K M D a u
  have hb : actualVirtualReplay K M D a (priorOffers a u) = b :=
    actualVirtualReplay_causal K M D a ha u
  have hp : priorOffers a (priorOffers a u) = priorOffers a u := by
    funext d
    by_cases hd : (u d).1 < a
    · simp [priorOffers,hd]
    · have hh : ¬ (2:ℝ) < a := by linarith
      simp [priorOffers,hd,hh]
  change _ = if b e.val.1 ≠ b e.val.2 then _ else 0
  by_cases h : b e.val.1 ≠ b e.val.2
  · rw [if_pos h]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with w hw
    change (if actualVirtualReplay K M D a (priorOffers a u) e.val.1 ≠
      actualVirtualReplay K M D a (priorOffers a u) e.val.2 ∧ 0 ≤ w then
      w*classAcceptedWeight K M D (priorOffers a u) a e w else 0) = _
    rw [hb, if_pos ⟨h,hw.1⟩]
    unfold classAcceptedWeight
    rw [hb,hp]
  · rw [if_neg h]
    have hz : ∫ _ : ℝ, (0:ℝ) ∂unitUniform = 0 := by simp
    refine (integral_congr_ae ?_).trans hz
    filter_upwards with w
    change (if actualVirtualReplay K M D a (priorOffers a u) e.val.1 ≠
      actualVirtualReplay K M D a (priorOffers a u) e.val.2 ∧ 0 ≤ w then _ else 0) = _
    rw [hb, if_neg (fun hh => h hh.1)]

theorem genuine_exact_adaptive_price_drift (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) (ha : a ≤ 1) :
    replayRateStrict (genuinePaidScore K M D) u a =
      ∑ i : ActiveType K, (1-a)⁻¹ *
        (∑ e ∈ classUnseen (classEdges (actualVirtualReplay K M D a u) K i) u a,
          ∫ w,w*classAcceptedWeight K M D u a e w ∂unitUniform) := by
  let b := actualVirtualReplay K M D a u
  let C (i : ActiveType K) := classEdges b K i
  let A (e : CompleteEdge n) := ∫ w,w*classAcceptedWeight K M D u a e w ∂unitUniform
  have hb : validVirtual b K := actualVirtualReplay_valid K hK M D a u
  have hterms (e : CompleteEdge n) :
      (if b e.val.1 ≠ b e.val.2 then A e else 0) =
        ∑ i : ActiveType K, if e ∈ C i then A e else 0 := by
    by_cases hh : b e.val.1 = b e.val.2
    · have hv (i : ActiveType K) : e ∉ C i := classEdges_inactive_none b e hh i
      simp [hh,hv]
    · obtain ⟨i,hi,hq⟩ := classEdges_active_existsUnique b hb e hh
      have hi' : e ∈ C i := hi
      rw [Finset.sum_eq_single i]
      · simp [hi',hh]
      · intro j _ hj
        exact if_neg (fun he => hj (hq j he))
      · simp
  have hsplit : (∑ e : CompleteEdge n,
      if a < (u e).1 then (if b e.val.1 ≠ b e.val.2 then A e else 0) else 0) =
    ∑ i : ActiveType K, ∑ e ∈ classUnseen (C i) u a, A e := by
    simp_rw [classUnseen,Finset.sum_filter]
    have hC (i : ActiveType K) :
        (∑ e ∈ C i, if a < (u e).1 then A e else 0) =
        ∑ e : CompleteEdge n, if e ∈ C i then (if a < (u e).1 then A e else 0) else 0 := by
      rw [← Finset.sum_filter (fun e : CompleteEdge n => e ∈ C i),Finset.filter_univ_mem]
    simp_rw [hC]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [hterms]
    by_cases ht : a < (u e).1 <;> simp [ht]
  unfold replayRateStrict
  simp_rw [genuine_price_integral K M D u a ha]
  change (1-a)⁻¹ * (∑ e : CompleteEdge n,
      if a < (u e).1 then (if b e.val.1 ≠ b e.val.2 then A e else 0) else 0) = _
  rw [hsplit,Finset.mul_sum]

theorem genuine_adaptive_price_lower (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (u : OfferSample (CompleteEdge n)) (a : ℝ) (ha : a < 1)
    (hn : 0 < n) :
    (∑ i : ActiveType K,
      normalizedUnseen n a (classEdges (actualVirtualReplay K M D a u) K i) u *
      (genuineAdaptiveControl K M D u a i)^2/2) ≤ replayRateStrict (genuinePaidScore K M D) u a := by
  rw [genuine_exact_adaptive_price_drift K hK M D u a ha.le]
  exact Finset.sum_le_sum (fun i _ => actual_class_cheapest_price K M D hD _ u a ha hn)

#print axioms genuine_adaptive_price_lower
