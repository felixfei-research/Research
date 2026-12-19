import AABPoissonLowerExpected
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 900000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def horizonScaleOffer {n : ℕ} (h : ℝ) (z : CheapPhysicalOffer n) : CheapPhysicalOffer n :=
  (h⁻¹*z.1,z.2.1,h*z.2.2)

theorem horizonScaleOffer_measurable {n : ℕ} (h : ℝ) :
    Measurable (horizonScaleOffer (n:=n) h) :=
  (measurable_const.mul measurable_fst).prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_const.mul (measurable_snd.comp measurable_snd)))

theorem horizonScaleOffer_inverse {n : ℕ} {h : ℝ} (hh : h≠0) (z : CheapPhysicalOffer n) :
    horizonScaleOffer h⁻¹ (horizonScaleOffer h z) = z := by
  rcases z with ⟨t,e,x⟩
  simp [horizonScaleOffer, ← mul_assoc, hh]

def horizonScaleMeasEquiv {n : ℕ} {h : ℝ} (hh : h≠0) : CheapPhysicalOffer n ≃ᵐ CheapPhysicalOffer n where
  toFun := horizonScaleOffer h
  invFun := horizonScaleOffer h⁻¹
  left_inv := horizonScaleOffer_inverse hh
  right_inv := by intro z; simpa using horizonScaleOffer_inverse (inv_ne_zero hh) z
  measurable_toFun := horizonScaleOffer_measurable h
  measurable_invFun := horizonScaleOffer_measurable h⁻¹

theorem horizonScale_full_physical_intensity {n : ℕ} {h : ℝ} (hh : 0<h) :
    (fullPhysicalOfferIntensity n).map (horizonScaleOffer h) = fullPhysicalOfferIntensity n := by
  let μ : Measure ℝ := volume
  let ν : Measure (CompleteEdge n) := Measure.count
  have ht : Measurable (fun x : ℝ => h⁻¹*x) := measurable_const.mul measurable_id
  have hp : Measurable (fun x : ℝ => h*x) := measurable_const.mul measurable_id
  change (μ.prod (ν.prod μ)).map
    (Prod.map (fun x => h⁻¹*x) (Prod.map id (fun x => h*x))) = _
  rw [← Measure.map_prod_map _ _ ht (measurable_id.prodMap hp),
    ← Measure.map_prod_map _ _ measurable_id hp, Measure.map_id]
  unfold μ
  rw [Real.map_volume_mul_left (inv_ne_zero hh.ne'), Real.map_volume_mul_left hh.ne',
    inv_inv, abs_of_pos hh, abs_of_pos (inv_pos.mpr hh)]
  rw [Measure.prod_smul_right,Measure.prod_smul_left, Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul hh.le,mul_inv_cancel₀ hh.ne',ENNReal.ofReal_one,one_smul]
  rfl

def horizonPhysicalRectangle (n : ℕ) (h L : ℝ) : Set (CheapPhysicalOffer n) :=
  Set.Ioc 0 h ×ˢ (Set.univ ×ˢ Set.Ioc 0 L)

theorem horizonPhysicalRectangle_measurable (n : ℕ) (h L : ℝ) :
    MeasurableSet (horizonPhysicalRectangle n h L) :=
  measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc)

theorem horizonScale_rectangle_preimage {n : ℕ} {h : ℝ} (hh : 0<h) (L : ℝ) :
    horizonScaleOffer h ⁻¹' horizonPhysicalRectangle n 1 L =
      horizonPhysicalRectangle n h (L/h) := by
  ext z
  simp only [Set.mem_preimage,horizonPhysicalRectangle,horizonScaleOffer,Set.mem_prod,
    Set.mem_univ,true_and,Set.mem_Ioc]
  rw [inv_mul_eq_div]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    exact ⟨⟨(div_pos_iff_of_pos_right hh).mp ha,by simpa using (div_le_iff₀ hh).mp hb⟩,
      (mul_pos_iff_of_pos_left hh).mp hc, (le_div_iff₀ hh).mpr (by simpa [mul_comm] using hd)⟩
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    exact ⟨⟨div_pos ha hh,(div_le_iff₀ hh).mpr (by simpa using hb)⟩,
      mul_pos hh hc,by simpa [mul_comm] using (le_div_iff₀ hh).mp hd⟩

theorem horizonScale_restricted_physical_intensity {n : ℕ} {h : ℝ} (hh : 0<h) (L : ℝ) :
    ((fullPhysicalOfferIntensity n).restrict (horizonPhysicalRectangle n h (L/h))).map
      (horizonScaleOffer h) =
      (fullPhysicalOfferIntensity n).restrict (horizonPhysicalRectangle n 1 L) := by
  rw [← horizonScale_rectangle_preimage hh]
  let E := horizonScaleMeasEquiv (n:=n) hh.ne'
  change ((fullPhysicalOfferIntensity n).restrict (E ⁻¹' _)).map E = _
  rw [← E.restrict_map]
  change ((fullPhysicalOfferIntensity n).map (horizonScaleOffer h)).restrict _ = _
  rw [horizonScale_full_physical_intensity hh]

def horizonWindowCount {n : ℕ} (h L : ℝ) (N : ℕ) (p : UnboundedPoissonTape n)
    (U : PhysicalCountQuery n) : ℕ :=
  ∑ j : Fin N, poissonTapeCount
    ((shiftedPoissonOffer j.val ⁻¹' horizonPhysicalRectangle n h (L/h)) ∩
      ((horizonScaleOffer h ∘ shiftedPoissonOffer j.val) ⁻¹' U.val)) (p j.val)

theorem horizonWindowCount_measurable {n : ℕ} (h L : ℝ) (N : ℕ) :
    Measurable (horizonWindowCount (n:=n) h L N) :=
  measurable_pi_lambda _ fun q => Finset.measurable_sum _ fun j _ =>
    (poissonTapeCount_measurable _ ((shiftedOffer_measurable j.val
      (horizonPhysicalRectangle_measurable n h (L/h))).inter
      ((horizonScaleOffer_measurable h).comp (shiftedOffer_measurable j.val) q.property))).comp
        (measurable_pi_apply j.val)

theorem horizonPhysicalRectangle_mass {n : ℕ} (h L : ℝ) (hh : 0<h) (hL : 0<L) :
    (fullPhysicalOfferIntensity n).restrict (horizonPhysicalRectangle n h L) Set.univ =
      ENNReal.ofReal h * ((Fintype.card (CompleteEdge n):ℝ≥0∞) * ENNReal.ofReal L) := by
  rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  unfold fullPhysicalOfferIntensity horizonPhysicalRectangle
  rw [Measure.prod_prod,Measure.prod_prod,Measure.count_univ,Real.volume_Ioc,Real.volume_Ioc,
    sub_zero,sub_zero,ENat.card_eq_coe_fintype_card,ENat.toENNReal_coe]

theorem horizonWindowCount_full_Borel_law {n : ℕ} (hn : 2≤n) {h L : ℝ}
    (hh : 0<h) (hh1 : h≤1) (hL : 0<L) {J N : ℕ} (hJ : L/h≤J) (hN : L≤N) :
    (unboundedPoissonTapeLaw n hn).map (horizonWindowCount h L J) =
      (unboundedPoissonTapeLaw n hn).map (horizonWindowCount 1 L N) := by
  let P := unboundedPoissonTapeLaw n hn
  haveI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  apply measure_map_count_code_from_finite_queries P P (horizonWindowCount h L J)
    (horizonWindowCount 1 L N) (horizonWindowCount_measurable h L J)
    (horizonWindowCount_measurable 1 L N)
  intro d u
  let W := horizonPhysicalRectangle n h (L/h)
  let V := horizonPhysicalRectangle n 1 L
  have hW : W ⊆ physicalBoundedPrice n J := by
    rintro z ⟨ht,he,hx⟩
    exact ⟨⟨ht.1,ht.2.trans hh1⟩,he,hx.1,hx.2.trans hJ⟩
  have hV : V ⊆ physicalBoundedPrice n N := by
    rintro z ⟨ht,he,hx⟩
    exact ⟨ht,he,hx.1,hx.2.trans hN⟩
  have hQ : 0 < Fintype.card (CompleteEdge n) := completeEdge_card_pos hn
  have hQ' : (Fintype.card (CompleteEdge n):ℝ≥0∞) ≠ 0 := by exact_mod_cast hQ.ne'
  have hWpos : ((fullPhysicalOfferIntensity n).restrict W) Set.univ ≠ 0 := by
    rw [horizonPhysicalRectangle_mass h (L/h) hh (div_pos hL hh)]
    exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hh) (mul_ne_zero hQ'
      (ENNReal.ofReal_ne_zero_iff.mpr (div_pos hL hh)))
  have hVpos : ((fullPhysicalOfferIntensity n).restrict V) Set.univ ≠ 0 := by
    rw [horizonPhysicalRectangle_mass 1 L (by norm_num) hL]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hQ' (ENNReal.ofReal_ne_zero_iff.mpr hL))
  have E := physical_window_unbounded_tape_count_law hn W
    (horizonPhysicalRectangle_measurable n h (L/h)) hW (horizonScaleOffer h)
    (horizonScaleOffer_measurable h) hWpos d (fun j => (u j).val) (fun j => (u j).property)
  have H := physical_window_unbounded_tape_count_law hn V
    (horizonPhysicalRectangle_measurable n 1 L) hV (horizonScaleOffer 1)
    (horizonScaleOffer_measurable 1) hVpos d (fun j => (u j).val) (fun j => (u j).property)
  have hscale : (horizonScaleOffer (n:=n) 1) = id := by
    funext z
    simp [horizonScaleOffer]
  dsimp only at E H
  rw [horizonScale_restricted_physical_intensity hh L] at E
  rw [hscale,Measure.map_id] at H
  have eq : (fun (p : UnboundedPoissonTape n) j => horizonWindowCount 1 L N p (u j)) =
      fun p j => ∑ i : Fin N, poissonTapeCount
        ((shiftedPoissonOffer i.val ⁻¹' V) ∩ ((id ∘ shiftedPoissonOffer i.val) ⁻¹' (u j).val)) (p i.val) := by
    funext p j
    simp only [horizonWindowCount,div_one,hscale,V]
  rw [eq]
  exact E.symm.trans H

def scaledHorizonQuery {n : ℕ} (h : ℝ) (q : PoissonHistoryQuery n) (j : ℕ) :
    PoissonHistoryQuery n :=
  ⟨j,⟨(horizonScaleOffer h ∘ shiftedPoissonOffer j) ⁻¹' (physicalLowerStripQuery q).val,
    (horizonScaleOffer_measurable h).comp (shiftedOffer_measurable j)
      (physicalLowerStripQuery q).property⟩⟩

def horizonReindexHistory {n : ℕ} (h : ℝ) (H : PoissonHistoryQuery n → ℕ)
    (q : PoissonHistoryQuery n) : ℕ :=
  ∑ j : Fin (⌈((q.1:ℝ)+1)/h⌉₊+1), H (scaledHorizonQuery h q j.val)

theorem horizonReindexHistory_measurable {n : ℕ} (h : ℝ) :
    Measurable (horizonReindexHistory (n:=n) h) :=
  measurable_pi_lambda _ fun q => Finset.measurable_sum _ fun j _ => measurable_pi_apply (scaledHorizonQuery h q j.val)

theorem horizonReindexHistory_capped {n : ℕ} {h L : ℝ} (hh : 0<h) {J : ℕ}
    (hJ : L/h≤J) (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1), 0<((p j).2 i).1 ∧ 0<((p j).2 i).2.2)
    (ht : ∀ j (i : Fin (p j).1), ((p j).2 i).1 ≠ h)
    (q : PoissonHistoryQuery n) (hL : (q.1:ℝ)+1 ≤ L) :
    horizonReindexHistory h (poissonStrictPastCounts h p) q =
      horizonWindowCount h L J p (physicalLowerStripQuery q) := by
  let B : ℕ := ⌈((q.1:ℝ)+1)/h⌉₊+1
  let g (j : ℕ) := poissonStrictPastCounts h p (scaledHorizonQuery h q j)
  have h0 (j : ℕ) (hj : ((q.1:ℝ)+1)/h ≤ j) : g j=0 := by
    unfold g poissonStrictPastCounts scaledHorizonQuery poissonTapeCount
    apply Finset.card_eq_zero.mpr
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    rintro ⟨hx,_⟩
    have hx' : h*((j:ℝ)+((p j).2 i).2.2) ≤ (q.1:ℝ)+1 := hx.1.2
    have hi' := (div_le_iff₀ hh).mp hj
    nlinarith only [hi',hx',mul_pos hh (hp j i).2]
  have hg (j : Fin J) : g j.val = poissonTapeCount
      ((shiftedPoissonOffer j.val ⁻¹' horizonPhysicalRectangle n h (L/h)) ∩
        ((horizonScaleOffer h ∘ shiftedPoissonOffer j.val) ⁻¹' (physicalLowerStripQuery q).val)) (p j.val) := by
    unfold g poissonStrictPastCounts scaledHorizonQuery poissonTapeCount
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_inter_iff,Set.mem_preimage]
    constructor
    · rintro ⟨hx,ha⟩
      have hx' : h*((j.val:ℝ)+((p j.val).2 i).2.2) ≤ (q.1:ℝ)+1 := hx.1.2
      have h1 : ((j.val:ℝ)+((p j.val).2 i).2.2) ≤ L/h :=
        (le_div_iff₀ hh).mpr (by linarith only [hx',hL])
      have h2 : 0 < (j.val:ℝ)+((p j.val).2 i).2.2 :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (hp j.val i).2
      exact ⟨⟨⟨(hp j.val i).1,ha.le⟩,Set.mem_univ _,h2,h1⟩,hx⟩
    · rintro ⟨ha,hx⟩
      exact ⟨hx,lt_of_le_of_ne ha.1.2 (ht j.val i)⟩
  calc
    _ = ∑ j : Fin B,g j.val := rfl
    _ = ∑' j : ℕ,g j := by
      rw [Fin.sum_univ_eq_sum_range,tsum_eq_sum (s:=Finset.range B)]
      intro j hj
      apply h0
      have hbj : B≤j := Nat.le_of_not_lt (fun H => hj (Finset.mem_range.mpr H))
      exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈((q.1:ℝ)+1)/h⌉₊≤j by omega))
    _ = ∑ j : Fin J,g j.val := by
      rw [Fin.sum_univ_eq_sum_range,tsum_eq_sum (s:=Finset.range J)]
      intro j hj
      have hj' : J≤j := Nat.le_of_not_lt (fun H => hj (Finset.mem_range.mpr H))
      exact h0 j (((div_le_div_of_nonneg_right hL hh.le).trans hJ).trans (by exact_mod_cast hj'))
    _ = _ := Finset.sum_congr rfl (fun j _ => hg j)

theorem horizonReindexHistory_one {n : ℕ} (t : ℝ) (p : UnboundedPoissonTape n)
    (hs : ∀ j (i : Fin (p j).1), ((p j).2 i).2.2 ∈ Set.Ioc (0:ℝ) 1) :
    horizonReindexHistory 1 (poissonStrictPastCounts t p) = poissonStrictPastCounts t p := by
  funext q
  let B : ℕ := ⌈((q.1:ℝ)+1)/1⌉₊+1
  have hB : q.1 < B := by
    have H := Nat.le_ceil ((q.1:ℝ)+1)
    have H' : q.1+1 ≤ ⌈(q.1:ℝ)+1⌉₊ := by exact_mod_cast H
    simp only [B,div_one]
    omega
  let j₀ : Fin B := ⟨q.1,hB⟩
  unfold horizonReindexHistory
  rw [Finset.sum_eq_single j₀]
  · unfold poissonStrictPastCounts scaledHorizonQuery poissonTapeCount
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_inter_iff,Set.mem_preimage,
      Function.comp_apply,show horizonScaleOffer (n:=n) 1 (shiftedPoissonOffer q.1 ((p q.1).2 i)) =
        shiftedPoissonOffer q.1 ((p q.1).2 i) by simp [horizonScaleOffer]]
    change (horizonScaleOffer 1 (shiftedPoissonOffer q.1 ((p q.1).2 i)) ∈ _ ∧ _) ↔ _
    rw [show horizonScaleOffer (n:=n) 1 (shiftedPoissonOffer q.1 ((p q.1).2 i)) =
        shiftedPoissonOffer q.1 ((p q.1).2 i) by simp [horizonScaleOffer],
      shifted_offer_mem_physicalLowerStripQuery _ _ _ (hs q.1 i)]
    simp [j₀]
  · intro j _ hj
    unfold poissonStrictPastCounts scaledHorizonQuery poissonTapeCount
    apply Finset.card_eq_zero.mpr
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false,
      Set.mem_inter_iff,Set.mem_preimage,Function.comp_apply,
      show horizonScaleOffer (n:=n) 1 (shiftedPoissonOffer j.val ((p j.val).2 i)) =
        shiftedPoissonOffer j.val ((p j.val).2 i) by simp [horizonScaleOffer]]
    rintro ⟨H,_⟩
    exact hj (Fin.ext ((shifted_offer_mem_physicalLowerStripQuery _ _ _ (hs j.val i)).mp H).1)
  · simp

theorem actual_horizon_scaled_count_profile_law {n : ℕ} (hn : 2≤n) {h : ℝ}
    (hh : 0<h) (hh1 : h≤1) :
    (unboundedPoissonTapeLaw n hn).map
      (horizonReindexHistory h ∘ poissonStrictPastCounts h) =
    (unboundedPoissonTapeLaw n hn).map (poissonStrictPastCounts 1) := by
  let P := unboundedPoissonTapeLaw n hn
  haveI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  haveI : IsProbabilityMeasure (unitPricePoissonStrip n) := unitPricePoissonStrip_probability hn
  let C (h : ℝ) := horizonReindexHistory (n:=n) h ∘ poissonStrictPastCounts h
  have hc (h : ℝ) : Measurable (C h) :=
    (horizonReindexHistory_measurable h).comp (poissonStrictPastCounts_measurable h)
  have hs : ∀ᵐ p ∂P, ∀ j (i : Fin (p j).1),
        0<((p j).2 i).1 ∧ ((p j).2 i).2.2 ∈ Set.Ioc (0:ℝ) 1 := by
    filter_upwards [unboundedPoissonTape_shifted_support hn] with p hs
    intro j i
    have hx := (hs j i).2
    change (j:ℝ)< (j:ℝ)+((p j).2 i).2.2 ∧ (j:ℝ)+((p j).2 i).2.2≤(j:ℝ)+1 at hx
    exact ⟨(hs j i).1.1,by constructor <;> linarith [hx.1,hx.2]⟩
  have ht (t : ℝ) : ∀ᵐ p ∂P, ∀ j (i : Fin (p j).1), ((p j).2 i).1≠t :=
    ae_all_iff.mpr (fun j => (measurePreserving_eval_infinitePi
      (fun _ : ℕ => unitPricePoissonStrip n) j).quasiMeasurePreserving.ae (unitStripe_clock_avoids hn t))
  have H : P.map (C h) = P.map (C 1) := by
    apply measure_map_count_code_from_finite_queries P P (C h) (C 1) (hc h) (hc 1)
    intro d u
    let L : ℝ := 1 + ∑ j : Fin d, (((u j).1:ℝ)+1)
    let N := ⌈L⌉₊+1
    let J := ⌈L/h⌉₊+1
    have hL : 0 < L := by positivity
    have hu (j : Fin d) : ((u j).1:ℝ)+1 ≤ L := by
      have e : ((u j).1:ℝ)+1 ≤ ∑ i : Fin d, (((u i).1:ℝ)+1) :=
        Finset.single_le_sum (f:=fun i : Fin d => ((u i).1:ℝ)+1) (fun _ _ => by positivity) (Finset.mem_univ j)
      unfold L
      linarith
    have hJ : L/h≤(J:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈L/h⌉₊)
    have hN : L≤(N:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈L⌉₊)
    let Q (g : PhysicalCountQuery n → ℕ) (j : Fin d) := g (physicalLowerStripQuery (u j))
    have hQ : Measurable Q := measurable_pi_lambda _ fun j => measurable_pi_apply (physicalLowerStripQuery (u j))
    have E := congrArg (fun m : Measure (PhysicalCountQuery n → ℕ) => m.map Q)
      (horizonWindowCount_full_Borel_law hn hh hh1 hL hJ hN)
    dsimp only at E
    rw [Measure.map_map hQ (horizonWindowCount_measurable h L J),
      Measure.map_map hQ (horizonWindowCount_measurable 1 L N)] at E
    refine (Measure.map_congr ?_).trans (E.trans (Measure.map_congr ?_).symm)
    · filter_upwards [hs,ht h] with p hps hpt
      funext j
      exact horizonReindexHistory_capped hh hJ p (fun j i => ⟨(hps j i).1,(hps j i).2.1⟩) hpt (u j) (hu j)
    · filter_upwards [hs,ht 1] with p hps hpt
      funext j
      exact horizonReindexHistory_capped (by norm_num : (0:ℝ)<1) (by simpa using hN) p
        (fun j i => ⟨(hps j i).1,(hps j i).2.1⟩) hpt (u j) (hu j)
  exact H.trans (Measure.map_congr (hs.mono fun p hp => horizonReindexHistory_one 1 p (fun j i => (hp j i).2)))

abbrev HorizonSourceIndex {n : ℕ} (p : UnboundedPoissonTape n) :=
  Σ j : ℕ, Fin (p j).1

def horizonSourceOffer {n : ℕ} (p : UnboundedPoissonTape n) (i : HorizonSourceIndex p) :
    CheapPhysicalOffer n :=
  shiftedPoissonOffer i.1 ((p i.1).2 i.2)

def horizonOutputLocal {n : ℕ} (h : ℝ) (j : ℕ) (z : CheapPhysicalOffer n) :
    CheapPhysicalOffer n :=
  let y := horizonScaleOffer h z
  (y.1,y.2.1,y.2.2-(j:ℝ))

abbrev HorizonStripeIndex {n : ℕ} (h : ℝ) (p : UnboundedPoissonTape n) (j : ℕ) :=
  Σ a : Fin (⌈((j:ℝ)+1)/h⌉₊+1),
    {i : Fin (p a.val).1 // ((p a.val).2 i).1 < h ∧
      (horizonScaleOffer h (shiftedPoissonOffer a.val ((p a.val).2 i))).2.2 ∈
        Set.Ioc (j:ℝ) ((j:ℝ)+1)}

def horizonStripeAtom {n : ℕ} {h : ℝ} {p : UnboundedPoissonTape n} {j : ℕ}
    (i : HorizonStripeIndex h p j) : CheapPhysicalOffer n :=
  horizonOutputLocal h j (horizonSourceOffer p ⟨i.1.val,i.2.val⟩)

def horizonReencodedTape {n : ℕ} (h : ℝ) (p : UnboundedPoissonTape n) :
    UnboundedPoissonTape n := fun j =>
  ⟨Fintype.card (HorizonStripeIndex h p j),
    horizonStripeAtom ∘ (Fintype.equivFin (HorizonStripeIndex h p j)).symm⟩

theorem horizonReencodedTape_fullCounts {n : ℕ} (h : ℝ) (p : UnboundedPoissonTape n)
    (q : PoissonHistoryQuery n) :
    poissonTapeCount q.2.val (horizonReencodedTape h p q.1) =
      horizonReindexHistory h (poissonStrictPastCounts h p) q := by
  unfold horizonReencodedTape horizonReindexHistory poissonStrictPastCounts scaledHorizonQuery
  let N := ⌈((q.1:ℝ)+1)/h⌉₊+1
  let M := Fintype.card (HorizonStripeIndex h p q.1)
  let U (a : Fin N) : Set (CheapPhysicalOffer n) :=
    ((horizonScaleOffer h ∘ shiftedPoissonOffer a.val) ⁻¹' (physicalLowerStripQuery q).val) ∩
      {z | z.1<h}
  let E : Fin M ≃ HorizonStripeIndex h p q.1 := (Fintype.equivFin _).symm
  let A : {i : HorizonStripeIndex h p q.1 // horizonStripeAtom i ∈ q.2.val} ≃
      Σ a : Fin N, {i : Fin (p a.val).1 // (p a.val).2 i ∈ U a} :=
    ⟨fun i => ⟨i.val.1,⟨i.val.2.val,⟨⟨i.val.2.property.2,i.property⟩,i.val.2.property.1⟩⟩⟩,
      fun i => ⟨⟨i.1,⟨i.2.val,i.2.property.2,i.2.property.1.1⟩⟩,i.2.property.1.2⟩,
      fun i => by cases i; rfl,fun i => by cases i; rfl⟩
  let F := (E.subtypeEquivOfSubtype (p:=fun i => horizonStripeAtom i∈q.2.val)).trans A
  change poissonTapeCount q.2.val ⟨M,horizonStripeAtom ∘ E⟩ =
    ∑ a : Fin N,poissonTapeCount (U a) (p a.val)
  have e : poissonTapeCount q.2.val ⟨M,horizonStripeAtom ∘ E⟩ =
      Fintype.card {i : Fin M // horizonStripeAtom (E i)∈q.2.val} :=
    (Fintype.card_of_subtype (Finset.univ.filter _) (fun i => Finset.mem_filter_univ i)).symm
  rw [e,Fintype.card_congr F,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  unfold poissonTapeCount
  apply Fintype.card_of_subtype
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem horizonReencodedTape_strictCounts {n : ℕ} {h t : ℝ} (hh : 0<h) (ht : t≤h)
    (p : UnboundedPoissonTape n) :
    poissonStrictPastCounts (h⁻¹*t) (horizonReencodedTape h p) =
      horizonReindexHistory h (poissonStrictPastCounts t p) := by
  funext q
  change poissonTapeCount (strictPriceHistoryProbe (h⁻¹*t) q).2.val
    (horizonReencodedTape h p (strictPriceHistoryProbe (h⁻¹*t) q).1) = _
  rw [horizonReencodedTape_fullCounts]
  simp only [horizonReindexHistory, strictPriceHistoryProbe]
  apply Finset.sum_congr rfl
  intro j _
  unfold poissonStrictPastCounts scaledHorizonQuery poissonTapeCount
  congr 1
  ext i
  simp only [physicalLowerStripQuery,Finset.mem_filter,Finset.mem_univ,true_and,
    Set.mem_inter_iff,Set.mem_preimage,Function.comp_apply,Set.mem_setOf_eq]
  have E (a : ℝ) : h⁻¹*a < h⁻¹*t ↔ a<t :=
    mul_lt_mul_left (inv_pos.mpr hh)
  have F : h⁻¹ * ((p j.val).2 i).1 < h⁻¹ * t ↔ ((p j.val).2 i).1 < t := E _
  change (((horizonScaleOffer h (shiftedPoissonOffer j.val ((p j.val).2 i))).2.2 ∈ _) ∧
    (horizonOutputLocal h q.1 (horizonSourceOffer p ⟨j.val,i⟩) ∈ q.2.val ∧
      h⁻¹ * ((p j.val).2 i).1 < h⁻¹*t)) ∧ ((p j.val).2 i).1 < h ↔
    (((horizonScaleOffer h (shiftedPoissonOffer j.val ((p j.val).2 i))).2.2 ∈ _) ∧
    horizonOutputLocal h q.1 (horizonSourceOffer p ⟨j.val,i⟩) ∈ q.2.val) ∧ ((p j.val).2 i).1 < t
  rw [F]
  exact ⟨fun H => ⟨⟨H.1.1,H.1.2.1⟩,H.1.2.2⟩,
    fun H => ⟨⟨H.1.1,H.1.2,H.2⟩,H.2.trans_le ht⟩⟩

def horizonScaledRule {n : ℕ} (h : ℝ) (A : PoissonCountCausalRule n) : PoissonCountCausalRule n where
  decide := fun p => A.decide (horizonScaleOffer h p.1, horizonReindexHistory h p.2)
  measurable_decide := A.measurable_decide.comp ((horizonScaleOffer_measurable h).prodMap
    (horizonReindexHistory_measurable h))

theorem horizonScaledRule_accepts_exact {n : ℕ} {h : ℝ} (hh : 0<h)
    (A : PoissonCountCausalRule n) (p : UnboundedPoissonTape n)
    (z : CheapPhysicalOffer n) (ht : z.1≤h) :
    (horizonScaledRule h A).accepts z p =
      A.accepts (horizonScaleOffer h z) (horizonReencodedTape h p) := by
  unfold PoissonCountCausalRule.accepts horizonScaledRule
  dsimp only
  change A.decide (horizonScaleOffer h z, horizonReindexHistory h (poissonStrictPastCounts z.1 p)) =
    A.decide (horizonScaleOffer h z, poissonStrictPastCounts (h⁻¹*z.1) (horizonReencodedTape h p))
  rw [horizonReencodedTape_strictCounts hh ht]

theorem positive_price_in_unique_unit_stripe {x : ℝ} (hx : 0<x) :
    ∃! j : ℕ, x∈Set.Ioc (j:ℝ) ((j:ℝ)+1) := by
  let j := ⌈x⌉₊-1
  have hj : j+1 = ⌈x⌉₊ := by
    have H := Nat.ceil_pos.mpr hx
    omega
  have hjR : (j:ℝ)+1 = (⌈x⌉₊:ℝ) := by exact_mod_cast hj
  have hmem : x∈Set.Ioc (j:ℝ) ((j:ℝ)+1) :=
    ⟨by linarith [Nat.ceil_lt_add_one hx.le],hjR ▸ Nat.le_ceil x⟩
  refine ⟨j,hmem,?_⟩
  intro k hk
  rcases lt_trichotomy k j with H|H|H
  · have hR : (k:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt H
    linarith [hmem.1,hk.2]
  · exact H
  · have hR : (j:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt H
    linarith [hmem.2,hk.1]

def horizonUnindex {n : ℕ} (h : ℝ) (p : UnboundedPoissonTape n)
    (i : HorizonSourceIndex (horizonReencodedTape h p)) :
    {a : HorizonSourceIndex p // (horizonSourceOffer p a).1 < h} :=
  let a := (Fintype.equivFin (HorizonStripeIndex h p i.1)).symm i.2
  ⟨⟨a.1.val,a.2.val⟩,a.2.property.1⟩

theorem horizonUnindex_offer_exact {n : ℕ} (h : ℝ) (p : UnboundedPoissonTape n)
    (i : HorizonSourceIndex (horizonReencodedTape h p)) :
    horizonSourceOffer (horizonReencodedTape h p) i =
      horizonScaleOffer h (horizonSourceOffer p (horizonUnindex h p i).val) := by
  rcases i with ⟨j,k⟩
  simp [horizonSourceOffer,shiftedPoissonOffer,horizonReencodedTape,horizonStripeAtom,
    horizonOutputLocal,horizonUnindex,horizonScaleOffer]

theorem horizonUnindex_bijective {n : ℕ} {h : ℝ} (hh : 0<h) (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1), 0<((p j).2 i).2.2) :
    Bijective (horizonUnindex h p) := by
  constructor
  · rintro ⟨j,i⟩ ⟨k,l⟩ E
    let a := (Fintype.equivFin (HorizonStripeIndex h p j)).symm i
    let b := (Fintype.equivFin (HorizonStripeIndex h p k)).symm l
    have e0 : (⟨a.1.val,a.2.val⟩ : HorizonSourceIndex p) = ⟨b.1.val,b.2.val⟩ := congrArg Subtype.val E
    have em : (horizonScaleOffer h (horizonSourceOffer p
        (⟨a.1.val,a.2.val⟩ : HorizonSourceIndex p))).2.2 ∈ Set.Ioc (j:ℝ) ((j:ℝ)+1) := a.2.property.2
    have en : (horizonScaleOffer h (horizonSourceOffer p
        (⟨a.1.val,a.2.val⟩ : HorizonSourceIndex p))).2.2 ∈ Set.Ioc (k:ℝ) ((k:ℝ)+1) := e0 ▸ b.2.property.2
    have ex : 0 < (horizonScaleOffer h (horizonSourceOffer p
        (⟨a.1.val,a.2.val⟩ : HorizonSourceIndex p))).2.2 :=
      (Nat.cast_nonneg j).trans_lt em.1
    obtain ⟨v,_,hv⟩ := positive_price_in_unique_unit_stripe ex
    have ek : j=k := (hv j em).trans (hv k en).symm
    subst k
    apply congrArg (Sigma.mk j)
    apply (Fintype.equivFin (HorizonStripeIndex h p j)).symm.injective
    have H : Injective (fun u : HorizonStripeIndex h p j =>
        (⟨u.1.val,u.2.val⟩ : HorizonSourceIndex p)) := by
      rintro ⟨u,iu⟩ ⟨v,iv⟩ e
      have ev : u=v := Fin.ext (congrArg Sigma.fst e)
      subst v
      have ei : iu=iv := Subtype.ext (eq_of_heq (Sigma.mk.inj e).2)
      subst iv
      rfl
    exact H e0
  · rintro ⟨⟨j,i⟩,hi⟩
    let z := horizonScaleOffer h (horizonSourceOffer p ⟨j,i⟩)
    have hz : 0<z.2.2 := mul_pos hh (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (hp j i))
    obtain ⟨k,hk,_⟩ := positive_price_in_unique_unit_stripe hz
    have hJ : j < ⌈((k:ℝ)+1)/h⌉₊+1 := by
      have H : (j:ℝ)≤((k:ℝ)+1)/h := (le_div_iff₀ hh).mpr (by
        have hx : h*((j:ℝ)+((p j).2 i).2.2) ≤ (k:ℝ)+1 := hk.2
        nlinarith only [hx,mul_pos hh (hp j i)])
      have J0 : j ≤ ⌈((k:ℝ)+1)/h⌉₊ := by exact_mod_cast H.trans (Nat.le_ceil _)
      omega
    let a : HorizonStripeIndex h p k := ⟨⟨j,hJ⟩,⟨i,hi,hk⟩⟩
    refine ⟨⟨k,Fintype.equivFin _ a⟩,?_⟩
    apply Subtype.ext
    exact congrArg (fun u : HorizonStripeIndex h p k => (⟨u.1.val,u.2.val⟩ : HorizonSourceIndex p))
      ((Fintype.equivFin (HorizonStripeIndex h p k)).symm_apply_apply a)

#print axioms horizonUnindex_bijective
#print axioms horizonUnindex_offer_exact
#print axioms horizonScaledRule_accepts_exact
#print axioms horizonReencodedTape_fullCounts
#print axioms actual_horizon_scaled_count_profile_law
#print axioms horizonReindexHistory_capped
#print axioms horizonWindowCount_full_Borel_law
#print axioms horizonScale_restricted_physical_intensity
end AABFluid
