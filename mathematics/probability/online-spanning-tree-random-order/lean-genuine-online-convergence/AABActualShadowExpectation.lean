import AABActualShadowCost

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}
attribute [local irreducible] actualVirtualReplay priorOffers inclusiveVirtualReplay genuinePaidTotal virtualComponentCount terminal virtualState

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem actual_offer_coordinates_support (n : ℕ) :
    ∀ᵐ u ∂genuineMarkedArrival (CompleteEdge n), ∀ e : CompleteEdge n, 0 ≤ (u e).2 ∧ (u e).2 ≤ 1 := by
  apply Filter.eventually_all.mpr
  intro e
  have hm : MeasurePreserving (fun u : OfferSample (CompleteEdge n) => (u e).2)
      (genuineMarkedArrival (CompleteEdge n)) unitUniform :=
    (measurePreserving_snd (μ:=unitUniform) (ν:=unitUniform)).comp
      (measurePreserving_eval (fun _ : CompleteEdge n => offerLaw) e)
  have h := ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))
  exact hm.quasiMeasurePreserving.tendsto_ae h

theorem shadowPaidAmount_measurable (D : Decision n) (hD : ∀ e, Measurable (D e)) (e : CompleteEdge n) :
    Measurable (fun u => shadowPaidAmount D u e) := by
  let t (u : OfferSample (CompleteEdge n)) := (u e).1
  let w (u : OfferSample (CompleteEdge n)) := (u e).2
  let b (u : OfferSample (CompleteEdge n)) := actualVirtualReplay n n D (t u) u
  have ht : Measurable t := measurable_fst.comp (measurable_pi_apply e)
  have hw : Measurable w := measurable_snd.comp (measurable_pi_apply e)
  have hp := priorOffers_joint_measurable.comp (ht.prodMk measurable_id)
  have hb : Measurable b := (actualVirtualReplay_measurable n n D hD).comp (ht.prodMk measurable_id)
  have hd : Measurable (fun u => D e (t u,priorOffers (t u) u,b u,w u)) :=
    (hD e).comp (ht.prodMk (hp.prodMk (hb.prodMk hw)))
  have hneq : MeasurableSet {u | b u e.val.1 ≠ b u e.val.2} :=
    hb ((Set.toFinite {q : VirtualPartition n | q e.val.1 ≠ q e.val.2}).measurableSet)
  unfold shadowPaidAmount shadowBought
  exact hw.piecewise ((measurableSet_le hw measurable_const).inter
    (((measurableSet_singleton true).preimage hd).inter hneq)) measurable_const

theorem shadowTotal_integrable (D : Decision n) (hD : ∀ e, Measurable (D e)) :
    Integrable (shadowTotal D) (genuineMarkedArrival (CompleteEdge n)) := by
  unfold shadowTotal
  apply integrable_finset_sum
  intro e _
  apply Integrable.of_bound (shadowPaidAmount_measurable D hD e).aestronglyMeasurable 1
  filter_upwards [actual_offer_coordinates_support n] with u hu
  unfold shadowPaidAmount
  split
  · simpa [Real.norm_eq_abs,abs_of_nonneg (hu e).1] using (hu e).2
  · norm_num

theorem completeEdge_card_double (n : ℕ) : 2*Fintype.card (CompleteEdge n) = n*n-n := by
  have he : cutEdges (Finset.univ : Finset (Fin n)) Finset.univ = Finset.univ := by
    ext e
    simp [mem_cutEdges]
  simpa [he] using cutEdges_internal_double_card (Finset.univ : Finset (Fin n))

theorem lateIndicator_eq (h m : ℝ) (e : CompleteEdge n) :
    (fun u : OfferSample (CompleteEdge n) =>
      if h < (u e).1 ∧ (u e).2 ≤ m/n then (1:ℝ) else 0) =
      ((fun u : OfferSample (CompleteEdge n) => u e) ⁻¹'
        (Set.Ioi h ×ˢ Set.Iic (m/(n:ℝ)))).indicator (fun _ => 1) := by
  funext u
  classical
  by_cases h' : h < (u e).1 ∧ (u e).2 ≤ m/n
  · have hm : u ∈ ((fun u : OfferSample (CompleteEdge n) => u e) ⁻¹'
        (Set.Ioi h ×ˢ Set.Iic (m/(n:ℝ)))) := h'
    rw [if_pos h',Set.indicator_of_mem hm]
  · have hm : u ∉ ((fun u : OfferSample (CompleteEdge n) => u e) ⁻¹'
        (Set.Ioi h ×ˢ Set.Iic (m/(n:ℝ)))) := h'
    rw [if_neg h',Set.indicator_of_notMem hm]

theorem lateCheapOfferCount_expectation_bound {h m : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1)
    (hm : 0 ≤ m) (hmn : m ≤ n) (hn : 0 < n) :
    (∫ u,lateCheapOfferCount h m u ∂genuineMarkedArrival (CompleteEdge n))/n ≤ (1-h)*m/2 := by
  let μ := genuineMarkedArrival (CompleteEdge n)
  let S := Set.Ioi h ×ˢ Set.Iic (m/(n:ℝ))
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Iic
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : 0 ≤ m/(n:ℝ) := div_nonneg hm hn'.le
  have hc1 : m/(n:ℝ) ≤ 1 := (div_le_one hn').mpr hmn
  have he (e : CompleteEdge n) :
      (∫ u,(if h < (u e).1 ∧ (u e).2 ≤ m/n then (1:ℝ) else 0) ∂μ) = (1-h)*(m/n) := by
    have ha := lateIndicator_eq h m e
    have hp : MeasurePreserving (fun u : OfferSample (CompleteEdge n) => u e) μ offerLaw :=
      measurePreserving_eval (fun _ : CompleteEdge n => offerLaw) e
    change _ = _
    rw [ha]
    change (∫ u,((fun u : OfferSample (CompleteEdge n) => u e) ⁻¹' S).indicator (fun _ => (1:ℝ)) u ∂μ) = _
    rw [integral_indicator (hp.measurable hS),integral_const,smul_eq_mul,mul_one]
    simp only [Measure.real,Measure.restrict_apply_univ]
    rw [← Measure.map_apply hp.measurable hS,hp.map_eq]
    unfold S offerLaw
    rw [Measure.prod_prod,unitUniform_late hh0,unitUniform_price_mass hc hc1,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hh),ENNReal.toReal_ofReal hc]
  have hi (e : CompleteEdge n) : Integrable (fun u : OfferSample (CompleteEdge n) =>
      (if h < (u e).1 ∧ (u e).2 ≤ m/n then (1:ℝ) else 0)) μ := by
    rw [lateIndicator_eq h m e]
    exact (integrable_const (1:ℝ)).indicator (hS.preimage (measurable_pi_apply e))
  unfold lateCheapOfferCount
  rw [integral_finset_sum _ (fun e _ => hi e)]
  simp_rw [he]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hcard : (Fintype.card (CompleteEdge n):ℝ) ≤ (n:ℝ)^2/2 := by
    have H := completeEdge_card_double n
    have HH : 2*(Fintype.card (CompleteEdge n):ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast (show 2*Fintype.card (CompleteEdge n) ≤ n^2 by rw [H,pow_two]; exact Nat.sub_le ..)
    linarith only [HH]
  calc
    _ ≤ ((n:ℝ)^2/2 * ((1-h)*(m/n)))/n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (sub_nonneg.mpr hh) hc)) hn'.le
    _ = _ := by field_simp [hn'.ne'] <;> ring

#print axioms lateCheapOfferCount_expectation_bound

theorem originalGenuineAuxiliaryCost_integrable (K : ℕ) (hK : 1 ≤ K) {M h A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hn : 0 < n) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) :
    Integrable (originalGenuineAuxiliaryCost K M h A D) (genuineMarkedArrival (CompleteEdge n)) := by
  let μ := genuineMarkedArrival (CompleteEdge n)
  let g := genuineCostCore K M h A D
  let f := originalGenuineAuxiliaryCost K M h A D
  have hg : Integrable g μ := genuineCostCore_integrable K hM h hA D hD hn
  have hB (u : OfferSample (CompleteEdge n)) : ‖f u-g u‖ ≤ A/n := by
    have hterm := terminal_gap_at_most_one K (inclusiveVirtualReplay_valid K hK M D u h) hA hn
    rw [Real.norm_eq_abs,abs_sub_comm]
    change |genuinePaidTotal K M D h u + terminal A (virtualState (inclusiveVirtualReplay K M D h u) K) -
      (genuinePaidTotal K M D h u + A * ((virtualComponentCount (inclusiveVirtualReplay K M D h u):ℝ)-1)/n)| ≤ _
    rw [add_sub_add_left_eq_sub]
    exact hterm
  have hm : AEStronglyMeasurable f μ := by
    let f' (u : OfferSample (CompleteEdge n)) := genuinePaidTotal K M D h u +
      A * ((virtualComponentCount (actualVirtualReplay K M D h u):ℝ)-1)/n
    have hmP : Measurable (genuinePaidTotal K M D h) := by
      unfold genuinePaidTotal
      exact Finset.measurable_sum Finset.univ (fun e _ => replayJump_measurable h (genuinePaidScore K M D)
        (genuinePaidScore_measurable K M D hD) e)
    have hmGraph : Measurable (fun u : OfferSample (CompleteEdge n) => actualVirtualReplay K M D h u) :=
      (actualVirtualReplay_measurable K M D hD).comp
        ((measurable_const : Measurable fun _ : OfferSample (CompleteEdge n) => h).prodMk measurable_id)
    have hmT : Measurable (fun u : OfferSample (CompleteEdge n) =>
      A*((virtualComponentCount (actualVirtualReplay K M D h u):ℝ)-1)/n) :=
      (measurable_of_finite (fun b : VirtualPartition n => A*((virtualComponentCount b:ℝ)-1)/n)).comp
        hmGraph
    have hp : Measurable f' := hmP.add hmT
    exact hp.aestronglyMeasurable.congr ((strict_inclusive_ae_at_fixed_time K M D h).mono (fun u hx =>
      congrArg (fun b : VirtualPartition n => genuinePaidTotal K M D h u+
        A*((virtualComponentCount b:ℝ)-1)/n) hx))
  have hdiff : Integrable (fun u => f u-g u) μ :=
    Integrable.of_bound (hm.sub hg.aestronglyMeasurable) (A/n) (ae_of_all _ hB)
  have hf : Integrable f μ := by
    convert hdiff.add hg using 1
    funext u
    simp
  exact hf

def trueSpanningPolicy (D : Decision n) : Prop :=
  (∀ e, Measurable (D e)) ∧ ∀ᵐ u ∂genuineMarkedArrival (CompleteEdge n),
    (selectedGraph n (shadowPurchasedList D u)).Connected

def trueSpanningExpectedCosts (n : ℕ) : Set ℝ :=
  {C | ∃ D : Decision n, trueSpanningPolicy D ∧
    C = ∫ u,shadowTotal D u ∂genuineMarkedArrival (CompleteEdge n)}

def trueSpanningExpectedValue (n : ℕ) : ℝ := sInf (trueSpanningExpectedCosts n)

theorem genuine_shadow_expected_lower_comparison (K : ℕ) (hK : 1 ≤ K) {h M m A : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hn : 0 < n) (hMn : M ≤ n) (hmn : m ≤ n)
    (hh0 : 0 ≤ h) (hh : h ≤ 1) (hA : 0 ≤ A) (D : Decision n) (hD : trueSpanningPolicy D) :
    genuineAuxiliaryValue K n M h A ≤
      (1+A/M+A/m)*(∫ u,shadowTotal D u ∂genuineMarkedArrival (CompleteEdge n)) + A*(1-h)*m/2 := by
  let μ := genuineMarkedArrival (CompleteEdge n)
  let D' := projectSpanningDecision D
  have hD' := projectSpanningDecision_measurable D hD.1
  have hDom : ∀ᵐ u ∂μ, originalGenuineAuxiliaryCost K M h A D' u ≤
     (1+A/M+A/m)*shadowTotal D u+A/n*lateCheapOfferCount h m u := by
    filter_upwards [hD.2,marked_clock_support (CompleteEdge n),actual_offer_coordinates_support n] with u H ht hw
    have hs := genuine_shadow_pathwise_lower_comparison K hK (h:=h) hM hm hn hMn hA D u
      (fun e => (ht e).2) (fun e => (hw e).1) H
    convert hs using 1 <;> ring
  have hI' : Integrable (originalGenuineAuxiliaryCost K M h A D') μ :=
    originalGenuineAuxiliaryCost_integrable K hK hM.le hA hn D' hD'
  have hS := (shadowTotal_integrable D hD.1).const_mul (1+A/M+A/m)
  have hLate : Integrable (lateCheapOfferCount h m) μ := by
    unfold lateCheapOfferCount
    apply integrable_finset_sum
    intro e _
    rw [lateIndicator_eq h m e]
    exact (integrable_const (1:ℝ)).indicator
      ((measurableSet_Ioi.prod measurableSet_Iic).preimage (measurable_pi_apply e))
  have hP := hLate.const_mul (A/(n:ℝ))
  have hi : (∫ u,originalGenuineAuxiliaryCost K M h A D' u ∂μ) ≤
     ∫ u,(1+A/M+A/m)*shadowTotal D u+A/n*lateCheapOfferCount h m u ∂μ :=
    integral_mono_ae hI' (hS.add hP) hDom
  rw [integral_add hS hP,integral_const_mul,integral_const_mul] at hi
  have hprice := lateCheapOfferCount_expectation_bound hh0 hh hm.le hmn hn
  have hp : A/(n:ℝ)*(∫ u,lateCheapOfferCount h m u ∂μ) ≤ A*(1-h)*m/2 := by
    have hv := mul_le_mul_of_nonneg_left hprice hA
    convert hv using 1 <;> ring
  obtain ⟨_,hB⟩ := genuineAuxiliaryCosts_valid K hK hM.le hA hn
  exact (csInf_le hB ⟨D',hD',rfl⟩).trans (hi.trans (add_le_add_left hp _))

theorem actual_spanning_inf_lower_comparison (K : ℕ) (hK : 1 ≤ K) {h M m A : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hn : 0 < n) (hMn : M ≤ n) (hmn : m ≤ n)
    (hh0 : 0 ≤ h) (hh : h ≤ 1) (hA : 0 ≤ A)
    (hne : (trueSpanningExpectedCosts n).Nonempty) :
    genuineAuxiliaryValue K n M h A ≤
      (1+A/M+A/m)*trueSpanningExpectedValue n + A*(1-h)*m/2 := by
  let a := 1+A/M+A/m
  let b := A*(1-h)*m/2
  have ha : 0 < a := by unfold a; positivity
  have h :
      (genuineAuxiliaryValue K n M h A-b)/a ≤ trueSpanningExpectedValue n := by
    apply le_csInf hne
    rintro x ⟨D,hD,rfl⟩
    apply (div_le_iff₀ ha).mpr
    have hs := genuine_shadow_expected_lower_comparison K hK hM hm hn hMn hmn hh0 hh hA D hD
    change genuineAuxiliaryValue K n M h A ≤ a*(∫ u,shadowTotal D u ∂genuineMarkedArrival (CompleteEdge n))+b at hs
    linarith only [hs]
  exact (sub_le_iff_le_add.mp ((div_le_iff₀ ha).mp h)).trans_eq (by unfold a b; ring)

#print axioms actual_spanning_inf_lower_comparison
