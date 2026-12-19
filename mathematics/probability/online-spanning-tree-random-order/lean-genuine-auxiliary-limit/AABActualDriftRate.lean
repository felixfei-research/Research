import AABActualClassPartition

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n K : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem genuine_score_eq_type (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a w : ℝ) (ha : a ≤ 1) (hn : 0 < n)
    (k : Fin K) (e : CompleteEdge n) (i : ActiveType K)
    (he : e ∈ classEdges (actualVirtualReplay K M D a u) K i) :
    virtualCoordinateScore K M D k e (a,priorOffers a u,w) =
      classAcceptedWeight K M D u a e w * (classJump K i k / n) := by
  let b := actualVirtualReplay K M D a u
  have hb : actualVirtualReplay K M D a (priorOffers a u) = b :=
    actualVirtualReplay_causal K M D a ha u
  have hp : priorOffers a (priorOffers a u) = priorOffers a u := by
    funext d
    by_cases hd : (u d).1 < a
    · simp [priorOffers,hd]
    · have hs : ¬ (2:ℝ) < a := by linarith
      simp [priorOffers,hd,hs]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd := classEdges_delta b (actualVirtualReplay_valid K hK M D a u) hn i e he k
  have hd' : virtualState (virtualMerge b K (b e.val.1) (b e.val.2)) K k -
      virtualState b K k = classJump K i k/n := (eq_div_iff hn').mpr (by simpa [mul_comm] using hd)
  change virtualState (virtualAccept K M D (priorOffers a u)
      (actualVirtualReplay K M D a (priorOffers a u)) e a w) K k -
    virtualState (actualVirtualReplay K M D a (priorOffers a u)) K k = _
  rw [hb]
  unfold virtualAccept classAcceptedWeight
  rw [hp]
  change virtualState (if w ≤ M/n ∧ D e (a,priorOffers a u,b,w) = true then
    virtualMerge b K (b e.val.1) (b e.val.2) else b) K k - virtualState b K k = _
  by_cases hh : w ≤ M/n ∧ D e (a,priorOffers a u,b,w) = true <;>
    simp [hh,hd',← show b = actualVirtualReplay K M D a u from rfl]

theorem genuine_score_inactive (K : ℕ) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a w : ℝ) (ha : a ≤ 1)
    (k : Fin K) (e : CompleteEdge n)
    (he : actualVirtualReplay K M D a u e.val.1 = actualVirtualReplay K M D a u e.val.2) :
    virtualCoordinateScore K M D k e (a,priorOffers a u,w) = 0 := by
  change virtualState (virtualAccept K M D (priorOffers a u)
     (actualVirtualReplay K M D a (priorOffers a u)) e a w) K k -
     virtualState (actualVirtualReplay K M D a (priorOffers a u)) K k = _
  rw [actualVirtualReplay_causal K M D a ha u]
  unfold virtualAccept virtualMerge
  split <;> simp [he]

theorem genuine_exact_adaptive_drift (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) (ha : a ≤ 1) (hn : 0 < n) (k : Fin K) :
    replayRateStrict (virtualCoordinateScore K M D k) u a =
      ∑ i : ActiveType K,
        normalizedUnseen n a (classEdges (actualVirtualReplay K M D a u) K i) u *
        classControl K M D (classEdges (actualVirtualReplay K M D a u) K i) u a * classJump K i k := by
  let b := actualVirtualReplay K M D a u
  let C (i : ActiveType K) := classEdges b K i
  let z (e : CompleteEdge n) := ∫ w,virtualCoordinateScore K M D k e (a,priorOffers a u,w) ∂unitUniform
  let A (e : CompleteEdge n) := ∫ w,classAcceptedWeight K M D u a e w ∂unitUniform
  have hb : validVirtual b K := actualVirtualReplay_valid K hK M D a u
  have hterms (e : CompleteEdge n) :
      z e = ∑ i : ActiveType K, if e ∈ C i then A e * (classJump K i k/n) else 0 := by
    by_cases hh : b e.val.1 = b e.val.2
    · have hz (w : ℝ) := genuine_score_inactive K M D u a w ha k e hh
      have hv (i : ActiveType K) : e ∉ C i := classEdges_inactive_none b e hh i
      simp [z,hz,hv]
    · obtain ⟨i,hi,hq⟩ := classEdges_active_existsUnique b hb e hh
      have hi' : e ∈ C i := hi
      rw [Finset.sum_eq_single i]
      · have hf (w : ℝ) := genuine_score_eq_type K hK M D u a w ha hn k e i hi
        simp only [hi',if_true]
        simp only [z,A,hf,integral_mul_const]
      · intro j _ hj
        exact if_neg (fun he => hj (hq j he))
      · simp
  change (1-a)⁻¹ * (∑ e : CompleteEdge n, if a < (u e).1 then z e else 0) = _
  have hsplit : (∑ e : CompleteEdge n, if a < (u e).1 then z e else 0) =
      ∑ i : ActiveType K, ∑ e ∈ classUnseen (C i) u a, A e * (classJump K i k/n) := by
    simp_rw [classUnseen,Finset.sum_filter]
    have hC (i : ActiveType K) :
        (∑ e ∈ C i, if a < (u e).1 then A e * (classJump K i k/n) else 0) =
        ∑ e : CompleteEdge n, if e ∈ C i then
          (if a < (u e).1 then A e * (classJump K i k/n) else 0) else 0 := by
      rw [← Finset.sum_filter (fun e : CompleteEdge n => e ∈ C i),Finset.filter_univ_mem]
    simp_rw [hC]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [hterms]
    by_cases ht : a < (u e).1
    · simp [ht]
    · simp [ht]
  rw [hsplit,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact classControl_factor K M D (C i) u a (classJump K i k) hn

#print axioms genuine_exact_adaptive_drift

def idealAdaptiveDrift (K : ℕ) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) (k : Fin K) : ℝ :=
  let b := actualVirtualReplay K M D a u
  ∑ i : ActiveType K, classIdealRate (virtualState b K) i *
    classControl K M D (classEdges b K i) u a * classJump K i k

theorem genuine_adaptive_drift_uniform_error (K : ℕ) (hK : 1 ≤ K) {M : ℝ} (hM : 0 ≤ M)
    (hMn : M ≤ n) (D : Decision n) (hD : ∀ e, Measurable (D e))
    (u : OfferSample (CompleteEdge n)) (hn : 0 < n) (k : Fin K)
    {a h Δ : ℝ} (ha : a ∈ Set.Icc 0 h) (hh : h < 1)
    (hu : ∀ U V : Finset (Fin n), |unseenCount a (cutEdges U V) u -
      (1-a)*(cutEdges U V).card| ≤ Δ) :
    |replayRateStrict (virtualCoordinateScore K M D k) u a - idealAdaptiveDrift K M D u a k| ≤
      (Fintype.card (ActiveType K):ℝ) *
        (2*M*((Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2))) := by
  let b := actualVirtualReplay K M D a u
  let E := (Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)
  have hE : 0 ≤ E := by
    have hΔ : 0 ≤ Δ := (abs_nonneg _).trans (hu ∅ ∅)
    exact div_nonneg (add_nonneg hΔ (by positivity))
      (mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg _))
  let R (i : ActiveType K) := normalizedUnseen n a (classEdges b K i) u - classIdealRate (virtualState b K) i
  let c (i : ActiveType K) := classControl K M D (classEdges b K i) u a
  let z (i : ActiveType K) := classJump K i k
  have hc (i : ActiveType K) : |c i| ≤ M := by
    have h := classControl_mem_Icc K M D hD (classEdges b K i) u a hn hM hMn
    exact (abs_of_nonneg h.1).le.trans h.2
  have hz (i : ActiveType K) : |z i| ≤ 2 := by
    cases i with
    | inl ij => simpa only [z,classJump,Real.norm_eq_abs] using smallJump_norm_le_two ij.1 ij.2 k
    | inr j => simpa only [z,classJump,Real.norm_eq_abs] using giantJump_norm_le_two j k
  rw [genuine_exact_adaptive_drift K hK M D u a (ha.2.trans hh.le) hn k]
  unfold idealAdaptiveDrift
  rw [← Finset.sum_sub_distrib]
  have hEq (i : ActiveType K) :
      normalizedUnseen n a (classEdges b K i) u * c i * z i -
       classIdealRate (virtualState b K) i * c i * z i = R i * c i * z i := by
    unfold R
    ring
  change |∑ i : ActiveType K, (normalizedUnseen n a (classEdges b K i) u * c i * z i -
       classIdealRate (virtualState b K) i * c i * z i)| ≤ _ 
  simp_rw [hEq]
  calc
    _ ≤ ∑ i : ActiveType K, |R i * c i * z i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ActiveType K, 2*M*E := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_mul]
      have hR : |R i| ≤ E := classEdges_normalized_error b hn u ha hh hu i
      calc
        _ ≤ E*M*2 := mul_le_mul_of_nonneg
          (mul_le_mul_of_nonneg hR (hc i) (abs_nonneg _) hM) (hz i) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        _ = _ := by ring
    _ = _ := by simp [E,nsmul_eq_mul]

#print axioms genuine_adaptive_drift_uniform_error
