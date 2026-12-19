import AABActualCostRateCompare

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1400000
variable {n K : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def deterministicThresholdDecision (K : ℕ) (c : ℝ → Rates K) : Decision n :=
  fun e z => decide (∃ i : ActiveType K, e ∈ classEdges z.2.2.1 K i ∧ z.2.2.2 ≤ c z.1 i/n)

theorem deterministicThresholdDecision_measurable (c : ℝ → Rates K)
    (hc : Measurable c) (e : CompleteEdge n) :
    Measurable (deterministicThresholdDecision K c e) := by
  classical
  let Z := ℝ × (OfferSample (CompleteEdge n) × (VirtualPartition n × ℝ))
  let S (i : ActiveType K) : Set Z :=
    {z | e ∈ classEdges z.2.2.1 K i ∧ z.2.2.2 ≤ c z.1 i/n}
  have hb : Measurable (fun z : Z => z.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hw : Measurable (fun z : Z => z.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hS (i : ActiveType K) : MeasurableSet (S i) :=
    (hb ((Set.toFinite {b : VirtualPartition n | e ∈ classEdges b K i}).measurableSet)).inter
      (measurableSet_le hw (((measurable_pi_apply i).comp (hc.comp measurable_fst)).div measurable_const))
  have hU := MeasurableSet.iUnion hS
  have hmeas : Measurable ((⋃ i, S i).piecewise (fun _ => true) (fun _ => false)) :=
    measurable_const.piecewise hU measurable_const
  have heq : deterministicThresholdDecision K c e =
      (⋃ i,S i).piecewise (fun _ => true) (fun _ => false) := by
    funext z
    simp only [deterministicThresholdDecision,Set.piecewise,mem_iUnion,S,mem_setOf_eq]
    split <;> simp_all
  rwa [heq]

theorem thresholdWeight_on_class {M : ℝ} (c : ℝ → Rates K) (hc : isControl M c)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) (e : CompleteEdge n) (i : ActiveType K)
    (hn : 0 < n)
    (he : e ∈ classEdges (actualVirtualReplay K M (deterministicThresholdDecision K c) a u) K i)
    (hK : 1 ≤ K) :
    (fun w => classAcceptedWeight K M (deterministicThresholdDecision K c) u a e w) =
      (Set.Iic (c a i/(n:ℝ))).indicator (fun _ => (1:ℝ)) := by
  let b := actualVirtualReplay K M (deterministicThresholdDecision K c) a u
  have hne : b e.val.1 ≠ b e.val.2 := fun h => classEdges_inactive_none b e h i he
  obtain ⟨j,hj,huni⟩ := classEdges_active_existsUnique b
    (actualVirtualReplay_valid K hK M (deterministicThresholdDecision K c) a u) e hne
  have hi : i=j := huni i he
  have hh (w : ℝ) : (∃ j' : ActiveType K, e ∈ classEdges b K j' ∧ w ≤ c a j'/n) ↔
      w ≤ c a i/n := by
    constructor
    · rintro ⟨j',hj',hw⟩
      rwa [huni j' hj',← hi] at hw
    · intro hw
      exact ⟨i,he,hw⟩
  have hd : c a i/(n:ℝ) ≤ M/n := div_le_div_of_nonneg_right ((hc.2 a).2 i) (Nat.cast_nonneg n)
  funext w
  unfold classAcceptedWeight deterministicThresholdDecision
  change (if w ≤ M/n ∧ decide (∃ j' : ActiveType K,
    e ∈ classEdges b K j' ∧ w ≤ c a j'/n) = true then 1 else 0) = _
  simp only [decide_eq_true_eq,hh]
  by_cases hw : w ≤ c a i/n
  · simp [hw,hw.trans hd]
  · simp [hw]

#print axioms thresholdWeight_on_class

theorem threshold_actualVolume_rate_exact (K : ℕ) (hK : 1 ≤ K) {M : ℝ}
    (c : ℝ → Rates K) (hc : isControl M c) (u : OfferSample (CompleteEdge n))
    (a : ℝ) (hn : 0 < n) (hMn : M ≤ n) (i : ActiveType K) :
    let D : Decision n := deterministicThresholdDecision K c
    let S := classEdges (actualVirtualReplay K M D a u) K i
    normalizedUnseen n a S u * genuineAdaptiveControl K M D u a i =
      normalizedUnseen n a S u * c a i := by
  dsimp only
  let D : Decision n := deterministicThresholdDecision K c
  let S := classEdges (actualVirtualReplay K M D a u) K i
  let T := classUnseen S u a
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have q0 : 0 ≤ c a i/(n:ℝ) := div_nonneg ((hc.2 a).1 i) hn'.le
  have q1 : c a i/(n:ℝ) ≤ 1 := (div_le_one hn').mpr (((hc.2 a).2 i).trans hMn)
  have hi (e : CompleteEdge n) (he : e ∈ T) :
      (∫ w,classAcceptedWeight K M D u a e w ∂unitUniform) = c a i/n := by
    have hs : e ∈ S := (Finset.mem_filter.mp he).1
    rw [show (fun w => classAcceptedWeight K M D u a e w) =
      (Set.Iic (c a i/(n:ℝ))).indicator (fun _ => (1:ℝ)) from
        thresholdWeight_on_class c hc u a e i hn hs hK]
    simp only [integral_indicator measurableSet_Iic,integral_const,smul_eq_mul,mul_one,
      Measure.real,Measure.restrict_apply_univ,unitUniform_price_mass q0 q1,ENNReal.toReal_ofReal q0]
  have hcount : unseenCount a S u = (T.card : ℝ) := by
    unfold unseenCount unseenIndicator T classUnseen
    rw [← Finset.sum_filter]
    simp
  change normalizedUnseen n a S u*classControl K M D S u a = normalizedUnseen n a S u*c a i
  by_cases hT : T.card = 0
  · have hz : normalizedUnseen n a S u = 0 := by rw [normalizedUnseen,hcount,hT]; simp
    simp [hz]
  · congr 1
    change (n:ℝ)*(∑ e ∈ T,∫ w,classAcceptedWeight K M D u a e w ∂unitUniform)/T.card = _
    rw [Finset.sum_congr rfl hi]
    simp only [Finset.sum_const,nsmul_eq_mul]
    have ht : (T.card:ℝ) ≠ 0 := by exact_mod_cast hT
    field_simp [ht,hn'.ne']

theorem threshold_actualCost_rate_exact (K : ℕ) (hK : 1 ≤ K) {M : ℝ}
    (c : ℝ → Rates K) (hc : isControl M c) (u : OfferSample (CompleteEdge n))
    (a : ℝ) (ha : a < 1) (hn : 0 < n) (hMn : M ≤ n) (i : ActiveType K) :
    let D : Decision n := deterministicThresholdDecision K c
    let S := classEdges (actualVirtualReplay K M D a u) K i
    (1-a)⁻¹ * (∑ e ∈ classUnseen S u a, ∫ w,w*classAcceptedWeight K M D u a e w ∂unitUniform) =
      normalizedUnseen n a S u * (c a i)^2/2 := by
  dsimp only
  let D : Decision n := deterministicThresholdDecision K c
  let S := classEdges (actualVirtualReplay K M D a u) K i
  let T := classUnseen S u a
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have q0 : 0 ≤ c a i/(n:ℝ) := div_nonneg ((hc.2 a).1 i) hn'.le
  have q1 : c a i/(n:ℝ) ≤ 1 := (div_le_one hn').mpr (((hc.2 a).2 i).trans hMn)
  have hi (e : CompleteEdge n) (he : e ∈ T) :
      (∫ w,w*classAcceptedWeight K M D u a e w ∂unitUniform) = (c a i/n)^2/2 := by
    have hs : e ∈ S := (Finset.mem_filter.mp he).1
    have h := congrFun (thresholdWeight_on_class c hc u a e i hn hs hK) 
    have heq (w : ℝ) : w * classAcceptedWeight K M D u a e w =
        (Set.Iic (c a i/(n:ℝ))).indicator id w := by
      rw [h w]
      by_cases hw : w ≤ c a i/n <;> simp [hw]
    simp only [heq,unitUniform_word_price_integral q0 q1]
  have hcount : unseenCount a S u = (T.card : ℝ) := by
    unfold unseenCount unseenIndicator T classUnseen
    rw [← Finset.sum_filter]
    simp
  change (1-a)⁻¹ * (∑ e ∈ T, ∫ w,w*classAcceptedWeight K M D u a e w ∂unitUniform) =
    normalizedUnseen n a S u * (c a i)^2/2
  rw [Finset.sum_congr rfl hi]
  simp only [normalizedUnseen,hcount,Finset.sum_const,nsmul_eq_mul]
  field_simp [(sub_pos.mpr ha).ne',hn'.ne']
  <;> ring

#print axioms threshold_actualVolume_rate_exact
#print axioms threshold_actualCost_rate_exact

theorem thresholdActualDrift_error (K : ℕ) (hK : 1 ≤ K) {M : ℝ}
    (c : ℝ → Rates K) (hc : isControl M c) (u : OfferSample (CompleteEdge n))
    (hn : 0 < n) (hM : 0 ≤ M) (hMn : M ≤ n) (k : Fin K)
    {a h Δ : ℝ} (ha : a ∈ Set.Icc 0 h) (hh : h < 1)
    (hcut : ∀ U V : Finset (Fin n), |unseenCount a (cutEdges U V) u -
      (1-a)*(cutEdges U V).card| ≤ Δ) :
    let D : Decision n := deterministicThresholdDecision K c
    |replayRateStrict (virtualCoordinateScore K M D k) u a -
        dynamics (virtualState (actualVirtualReplay K M D a u) K) (c a) k| ≤
      (Fintype.card (ActiveType K):ℝ)*(2*M*((Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2))) := by
  dsimp only
  let D : Decision n := deterministicThresholdDecision K c
  let b := actualVirtualReplay K M D a u
  let E := (Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)
  have hE : 0 ≤ E := div_nonneg (add_nonneg ((abs_nonneg _).trans (hcut ∅ ∅)) (by positivity))
    (mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg _))
  let J (i : ActiveType K) := classJump K i k
  let S (i : ActiveType K) := classEdges b K i
  let ERate (i : ActiveType K) := normalizedUnseen n a (S i) u -
    classIdealRate (virtualState b K) i
  have hc' (i : ActiveType K) : |c a i| ≤ M :=
    (abs_of_nonneg ((hc.2 a).1 i)).le.trans ((hc.2 a).2 i)
  have hJ (i : ActiveType K) : |J i| ≤ 2 := by
    cases i with
    | inl ij => simpa only [J,classJump,Real.norm_eq_abs] using smallJump_norm_le_two ij.1 ij.2 k
    | inr j => simpa only [J,classJump,Real.norm_eq_abs] using giantJump_norm_le_two j k
  have hD : dynamics (virtualState b K) (c a) k =
      ∑ i : ActiveType K, classIdealRate (virtualState b K) i*c a i*J i := by
    unfold dynamics drift qOf gOf
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    rfl
  change |replayRateStrict (virtualCoordinateScore K M D k) u a -
    dynamics (virtualState b K) (c a) k| ≤ _
  rw [genuine_exact_adaptive_drift K hK M D u a (ha.2.trans hh.le) hn k,hD,← Finset.sum_sub_distrib]
  have hs (i : ActiveType K) :
      normalizedUnseen n a (S i) u * classControl K M D (S i) u a * J i -
        classIdealRate (virtualState b K) i*c a i*J i = ERate i*c a i*J i := by
    have he := threshold_actualVolume_rate_exact K hK c hc u a hn hMn i
    change normalizedUnseen n a (S i) u * classControl K M D (S i) u a =
      normalizedUnseen n a (S i) u*c a i at he
    rw [he]
    unfold ERate
    ring
  change |∑ i : ActiveType K,
      (normalizedUnseen n a (S i) u * classControl K M D (S i) u a * J i -
        classIdealRate (virtualState b K) i*c a i*J i)| ≤ _
  simp_rw [hs]
  calc
    _ ≤ ∑ i : ActiveType K, |ERate i*c a i*J i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ActiveType K, 2*M*E := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_mul]
      have he : |ERate i| ≤ E := classEdges_normalized_error b hn u ha hh hcut i
      calc
        _ ≤ E*M*2 := mul_le_mul_of_nonneg (mul_le_mul_of_nonneg he (hc' i) (abs_nonneg _) hM)
          (hJ i) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        _ = _ := by ring
    _ = _ := by simp [E,nsmul_eq_mul]

theorem thresholdActualPrice_error (K : ℕ) (hK : 1 ≤ K) {M : ℝ}
    (c : ℝ → Rates K) (hc : isControl M c) (u : OfferSample (CompleteEdge n))
    (hn : 0 < n) (hM : 0 ≤ M) (hMn : M ≤ n)
    {a h Δ : ℝ} (ha : a ∈ Set.Icc 0 h) (hh : h < 1)
    (hcut : ∀ U V : Finset (Fin n), |unseenCount a (cutEdges U V) u -
      (1-a)*(cutEdges U V).card| ≤ Δ) :
    let D : Decision n := deterministicThresholdDecision K c
    |replayRateStrict (genuinePaidScore K M D) u a -
      running (virtualState (actualVirtualReplay K M D a u) K) (c a)| ≤
      (Fintype.card (ActiveType K):ℝ)*(M^2/2*((Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2))) := by
  dsimp only
  let D : Decision n := deterministicThresholdDecision K c
  let b := actualVirtualReplay K M D a u
  let E := (Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)
  let S (i : ActiveType K) := classEdges b K i
  let ERate (i : ActiveType K) := normalizedUnseen n a (S i) u -
    classIdealRate (virtualState b K) i
  have hE : 0 ≤ E := div_nonneg (add_nonneg ((abs_nonneg _).trans (hcut ∅ ∅)) (by positivity))
    (mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg _))
  change |replayRateStrict (genuinePaidScore K M D) u a - running (virtualState b K) (c a)| ≤ _
  rw [genuine_exact_adaptive_price_drift K hK M D u a (ha.2.trans hh.le),running_eq_activeTypes,
    ← Finset.sum_sub_distrib]
  have he (i : ActiveType K) :
      (1-a)⁻¹ * (∑ e ∈ classUnseen (S i) u a,
         ∫ w,w*classAcceptedWeight K M D u a e w ∂unitUniform) -
       classIdealRate (virtualState b K) i*(c a i)^2/2 = ERate i*(c a i)^2/2 := by
    rw [threshold_actualCost_rate_exact K hK c hc u a (ha.2.trans_lt hh) hn hMn i]
    unfold ERate
    ring
  change |∑ i : ActiveType K,
    ((1-a)⁻¹ * (∑ e ∈ classUnseen (S i) u a,
      ∫ w,w*classAcceptedWeight K M D u a e w ∂unitUniform) -
      classIdealRate (virtualState b K) i*(c a i)^2/2)| ≤ _
  simp_rw [he]
  calc
    _ ≤ ∑ i : ActiveType K, |ERate i*(c a i)^2/2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ActiveType K,M^2/2*E := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (c a i)),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have hr : |ERate i| ≤ E := classEdges_normalized_error b hn u ha hh hcut i
      have hci := mul_nonneg (sub_nonneg.mpr ((hc.2 a).2 i)) (add_nonneg hM ((hc.2 a).1 i))
      have hp : (c a i)^2 ≤ M^2 := by nlinarith only [hci]
      calc
        _ ≤ E*M^2/2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg hr hp (abs_nonneg _) (sq_nonneg _)) (by norm_num)
        _ = _ := by ring
    _ = _ := by simp [E,nsmul_eq_mul]

#print axioms thresholdActualDrift_error
#print axioms thresholdActualPrice_error
