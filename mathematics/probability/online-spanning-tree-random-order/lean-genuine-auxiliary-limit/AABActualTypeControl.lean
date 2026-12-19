import AABActualStateEstimate

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

def classUnseen (s : Finset (CompleteEdge n)) (u : OfferSample (CompleteEdge n)) (a : ℝ) :=
  s.filter (fun e => a < (u e).1)

def classAcceptedWeight (K : ℕ) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) (e : CompleteEdge n) (w : ℝ) : ℝ :=
  if w ≤ M/n ∧ D e (a,priorOffers a u,actualVirtualReplay K M D a u,w) = true then 1 else 0

def classControl (K : ℕ) (M : ℝ) (D : Decision n)
    (s : Finset (CompleteEdge n)) (u : OfferSample (CompleteEdge n)) (a : ℝ) : ℝ :=
  (n:ℝ) * (∑ e ∈ classUnseen s u a, ∫ w,classAcceptedWeight K M D u a e w ∂unitUniform) /
    (classUnseen s u a).card

theorem classControl_factor (K : ℕ) (M : ℝ) (D : Decision n)
    (s : Finset (CompleteEdge n)) (u : OfferSample (CompleteEdge n)) (a J : ℝ)
    (hn : 0 < n) :
    (1-a)⁻¹ * (∑ e ∈ classUnseen s u a,
      (∫ w,classAcceptedWeight K M D u a e w ∂unitUniform) * (J/n)) =
    normalizedUnseen n a s u * classControl K M D s u a * J := by
  classical
  have hcount : unseenCount a s u = ((classUnseen s u a).card : ℝ) := by
    unfold unseenCount unseenIndicator classUnseen
    rw [← Finset.sum_filter]
    simp
  rw [← Finset.sum_mul]
  unfold classControl normalizedUnseen
  rw [hcount]
  unfold classUnseen
  by_cases hs : (s.filter fun e => a < (u e).1).card = 0
  · have he := Finset.card_eq_zero.mp hs
    simp [he]
  · have hsr : ((s.filter fun e => a < (u e).1).card : ℝ) ≠ 0 := by exact_mod_cast hs
    have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    by_cases ha : a = 1
    · simp [ha]
    · have har : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
      field_simp
      <;> ring

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem classAcceptedWeight_measurable (K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (u : OfferSample (CompleteEdge n)) (a : ℝ) (e : CompleteEdge n) :
    Measurable (classAcceptedWeight K M D u a e) := by
  have hd : Measurable (fun w : ℝ => D e (a,priorOffers a u,actualVirtualReplay K M D a u,w)) :=
    (hD e).comp (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  exact (measurable_const : Measurable fun _ : ℝ => (1:ℝ)).piecewise
    (measurableSet_Iic.inter ((measurableSet_singleton true).preimage hd)) measurable_const

theorem classAcceptedWeight_integral_bounded (K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (u : OfferSample (CompleteEdge n)) (a : ℝ) (e : CompleteEdge n)
    (hp : 0 ≤ M/(n:ℝ)) (h1 : M/(n:ℝ) ≤ 1) :
    0 ≤ ∫ w,classAcceptedWeight K M D u a e w ∂unitUniform ∧
    (∫ w,classAcceptedWeight K M D u a e w ∂unitUniform) ≤ M/n := by
  let f := classAcceptedWeight K M D u a e
  let g := (Set.Iic (M/(n:ℝ))).indicator (fun _ : ℝ => (1:ℝ))
  have hf : ∀ w, 0 ≤ f w := by intro w; unfold f classAcceptedWeight; split <;> norm_num
  have hfg : ∀ w, f w ≤ g w := by
    intro w
    unfold f classAcceptedWeight g
    by_cases hw : w ≤ M/(n:ℝ)
    · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hw), true_and, hw]
      split <;> norm_num
    · simp [hw]
  refine ⟨integral_nonneg hf, ?_⟩
  have hIntg : Integrable g unitUniform := (integrable_const (1:ℝ)).indicator measurableSet_Iic
  have hIntf : Integrable f unitUniform :=
    hIntg.mono' (classAcceptedWeight_measurable K M D hD u a e).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs, abs_of_nonneg (hf w)] using hfg w)
  have hh : (∫ w,g w ∂unitUniform) = M/n := by
    simp only [g,integral_indicator measurableSet_Iic,integral_const,smul_eq_mul,mul_one,
      Measure.real,Measure.restrict_apply_univ,unitUniform_price_mass hp h1,ENNReal.toReal_ofReal hp]
  exact (integral_mono hIntf hIntg hfg).trans_eq hh

theorem classControl_mem_Icc (K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (s : Finset (CompleteEdge n)) (u : OfferSample (CompleteEdge n))
    (a : ℝ) (hn : 0 < n) (hM : 0 ≤ M) (hMn : M ≤ n) :
    classControl K M D s u a ∈ Set.Icc 0 M := by
  let T := classUnseen s u a
  let f e := ∫ w,classAcceptedWeight K M D u a e w ∂unitUniform
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := div_nonneg hM hn'.le
  have h1 : M/(n:ℝ) ≤ 1 := (div_le_one hn').mpr hMn
  have hf e := classAcceptedWeight_integral_bounded K M D hD u a e hp h1
  have h0 : 0 ≤ ∑ e ∈ T, f e := Finset.sum_nonneg (fun e _ => (hf e).1)
  have hle : (∑ e ∈ T, f e) ≤ (T.card:ℝ)*(M/n) := by
    simpa using (Finset.sum_le_sum fun e (_ : e ∈ T) => (hf e).2)
  change (n:ℝ) * (∑ e ∈ T,f e) / T.card ∈ Set.Icc 0 M
  by_cases hh : T.card = 0
  · simp [hh,hM]
  · have hc : 0 < (T.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hh
    refine ⟨div_nonneg (mul_nonneg hn'.le h0) hc.le, (div_le_iff₀ hc).mpr ?_⟩
    calc
      (n:ℝ) * (∑ e ∈ T,f e) ≤ (n:ℝ) * (T.card*(M/n)) :=
        mul_le_mul_of_nonneg_left hle hn'.le
      _ = M*T.card := by field_simp <;> ring

theorem virtualMerge_exact_smallClass_jump {K : ℕ} (b : VirtualPartition n)
    (hb : validVirtual b K) (hn : 0 < n) (i j k : Fin K) {x y : Fin n}
    (hx : x ∈ smallClass b i) (hy : y ∈ smallClass b j) (hxy : b x ≠ b y) :
    (n:ℝ) * (virtualState (virtualMerge b K (b x) (b y)) K k -
      virtualState b K k) = smallJump i j k := by
  have hx' : (blockMembers b (b x)).card = i.val+1 := (Finset.mem_filter.mp hx).2
  have hy' : (blockMembers b (b y)).card = j.val+1 := (Finset.mem_filter.mp hy).2
  have hsmall : ∀ z (i : Fin K), (blockMembers b (b z)).card = i.val+1 → b z ≠ none := by
    intro z i hzi hn'
    rw [hn'] at hzi
    rcases hb.1 with hzero | hgt
    · omega
    · have := i.isLt
      omega
  by_cases hcrit : (blockMembers b (b x)).card + (blockMembers b (b y)).card ≤ K
  · exact small_virtualMerge_delta b hn _ _ hxy (hsmall x i hx') (hsmall y j hy') i j hx' hy' hcrit k
  · exact overflow_virtualMerge_delta b hn _ _ hxy (hsmall x i hx') (hsmall y j hy') i j hx' hy'
      (lt_of_not_ge hcrit) k hb.1

theorem virtualMerge_exact_giantClass_jump {K : ℕ} (b : VirtualPartition n)
    (hb : validVirtual b K) (hn : 0 < n) (j k : Fin K) {x y : Fin n}
    (hx : x ∈ giantClass b K) (hy : y ∈ smallClass b j) :
    (n:ℝ) * (virtualState (virtualMerge b K (b x) (b y)) K k -
      virtualState b K k) = giantJump j k := by
  have hx' : K < (blockMembers b (b x)).card := (Finset.mem_filter.mp hx).2
  have hy' : (blockMembers b (b y)).card = j.val+1 := (Finset.mem_filter.mp hy).2
  have hx0 : b x = none := by
    cases h : b x
    · rfl
    · rw [h] at hx'
      exact False.elim (not_lt_of_ge (hb.2 _) hx')
  have hxy : b x ≠ b y := by
    intro he
    rw [he,hy'] at hx'
    have := j.isLt
    omega
  exact giant_virtualMerge_delta b hn _ _ hxy hx0 j hy' k hb.1 (actualMergeLabels_positive b x)
