import AABPoissonHorizonLaw
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1200000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
attribute [local irreducible] unrestrictedSpend unrestrictedGraph unrestrictedNumber horizonScaledRule

theorem horizonScaledRule_admissible_and_spend {n : ℕ} (hn : 2≤n) {h : ℝ} (hh : 0<h) (hh1 : h≤1)
    (A : PoissonCountCausalRule n) (ha : unrestrictedAdmissible hn 1 A) :
    unrestrictedAdmissible hn h (horizonScaledRule h A) ∧
    ENNReal.ofReal h * (∫⁻ p, unrestrictedSpend h (horizonScaledRule h A) p ∂unboundedPoissonTapeLaw n hn) =
      ∫⁻ p, unrestrictedSpend 1 A p ∂unboundedPoissonTapeLaw n hn := by
  let P := unboundedPoissonTapeLaw n hn
  haveI : IsProbabilityMeasure (unitPricePoissonStrip n) := unitPricePoissonStrip_probability hn
  haveI : StandardBorelSpace (CheapPhysicalOffer n) := inferInstance
  obtain ⟨code,hc,hci⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
    (α:=CheapPhysicalOffer n)
  obtain ⟨D,hd,hD⟩ := count_code_measurable_ordered_reconstruction hc hci (c:=Prod.fst) measurable_fst
  let F := poissonDecodeHistory hc D ∘ poissonStrictPastCounts 1
  let G := poissonDecodeHistory hc D ∘ horizonReindexHistory h ∘ poissonStrictPastCounts h
  have hf : Measurable F := (poissonDecodeHistory_measurable hc hd).comp (poissonStrictPastCounts_measurable 1)
  have hg : Measurable G := (poissonDecodeHistory_measurable hc hd).comp
    ((horizonReindexHistory_measurable h).comp (poissonStrictPastCounts_measurable h))
  have hmap : P.map G = P.map F := by
    unfold G F
    rw [← Measure.map_map (poissonDecodeHistory_measurable hc hd)
      ((horizonReindexHistory_measurable h).comp (poissonStrictPastCounts_measurable h)),
      ← Measure.map_map (poissonDecodeHistory_measurable hc hd) (poissonStrictPastCounts_measurable 1),
      actual_horizon_scaled_count_profile_law hn hh hh1]
  have ht : ∀ᵐ p ∂P, ∀ j (i : Fin (p j).1), ((p j).2 i).1<1 := by
    have H : ∀ᵐ p ∂P, ∀ j (i : Fin (p j).1), ((p j).2 i).1≠1 :=
      ae_all_iff.mpr (fun j => (measurePreserving_eval_infinitePi
        (fun _ : ℕ => unitPricePoissonStrip n) j).quasiMeasurePreserving.ae (unitStripe_clock_avoids hn 1))
    filter_upwards [H,unboundedPoissonTape_shifted_support hn] with p hp hs
    exact fun j i => lt_of_le_of_ne (hs j i).1.2 (hp j i)
  have hforig : ∀ᵐ p ∂P, unrestrictedSpend 1 A (F p) = unrestrictedSpend 1 A p ∧
      unrestrictedNumber 1 A (F p) = unrestrictedNumber 1 A p ∧
      unrestrictedGraph 1 A (F p) = unrestrictedGraph 1 A p := by
    filter_upwards [ht,unbounded_poisson_global_clock_distinct hn] with p hp hi
    have hinj (j : ℕ) : Injective (Prod.fst ∘ (p j).2) := by
      intro i k H
      exact eq_of_heq (Sigma.mk.inj (hi (a₁:=⟨j,i⟩) (a₂:=⟨j,k⟩) H)).2
    dsimp only [F,Function.comp_apply]
    rw [poissonDecodeHistory_normalized_exact p hp hinj hc D hD]
    exact unrestricted_stripePermute_outcomes p _ 1 A
  have hgorig : ∀ᵐ p ∂P, unrestrictedSpend 1 A (G p) =
        ENNReal.ofReal h * unrestrictedSpend h (horizonScaledRule h A) p ∧
      unrestrictedNumber 1 A (G p) = unrestrictedNumber h (horizonScaledRule h A) p ∧
      unrestrictedGraph 1 A (G p) = unrestrictedGraph h (horizonScaledRule h A) p := by
    filter_upwards [unboundedPoissonTape_shifted_support hn,unbounded_poisson_global_clock_distinct hn] with p hp hi
    have hs (j : ℕ) (i : Fin (p j).1) : 0<((p j).2 i).2.2 := by
      have hx := (hp j i).2.1
      change (j:ℝ)<(j:ℝ)+((p j).2 i).2.2 at hx
      linarith
    dsimp only [G,Function.comp_apply]
    rw [poissonDecodeHistory_scaled_exact hh p hi hc D hD]
    obtain ⟨hs',hn',hg'⟩ := unrestricted_stripePermute_outcomes (horizonReencodedTape h p) _ 1 A
    obtain ⟨H1,H2⟩ := horizon_spend_and_number_transport hh A p hs
    exact ⟨hs'.trans H1,hn'.trans H2,hg'.trans (horizon_graph_transport hh A p hs)⟩
  constructor
  · let E : Set (UnboundedPoissonTape n) := {p | (unrestrictedGraph 1 A p).IsTree ∧
        unrestrictedNumber 1 A p = ((n-1:ℕ):ℝ≥0∞)}
    have hE : MeasurableSet E :=
      ((Set.to_countable {g : SimpleGraph (Fin n) | g.IsTree}).measurableSet.preimage
        (unrestrictedGraph_measurable hn 1 A)).inter
          ((measurableSet_singleton _).preimage (unrestrictedNumber_measurable hn 1 A))
    have EF : ∀ᵐ p ∂P, F p∈E := by
      filter_upwards [ha,hforig] with p hp H
      change (unrestrictedGraph 1 A (F p)).IsTree ∧ unrestrictedNumber 1 A (F p) = _
      rw [H.2.1,H.2.2]
      exact hp
    have Em : ∀ᵐ p ∂P.map F, p∈E := (ae_map_iff hf.aemeasurable hE).mpr EF
    rw [← hmap] at Em
    have EG := (ae_map_iff hg.aemeasurable hE).mp Em
    filter_upwards [EG,hgorig] with p hp H
    change (unrestrictedGraph 1 A (G p)).IsTree ∧ unrestrictedNumber 1 A (G p) = _ at hp
    rw [H.2.1,H.2.2] at hp
    exact hp
  · have hm := unrestrictedSpend_measurable hn 1 A
    rw [← lintegral_const_mul _ (unrestrictedSpend_measurable hn h (horizonScaledRule h A))]
    calc
      _ = ∫⁻ p,unrestrictedSpend 1 A (G p) ∂P := lintegral_congr_ae (hgorig.mono fun _ H => H.1.symm)
      _ = ∫⁻ p,unrestrictedSpend 1 A p ∂P.map G := (lintegral_map hm hg).symm
      _ = ∫⁻ p,unrestrictedSpend 1 A p ∂P.map F := by rw [hmap]
      _ = ∫⁻ p,unrestrictedSpend 1 A (F p) ∂P := lintegral_map hm hf
      _ = _ := lintegral_congr_ae (hforig.mono fun _ H => H.1)

theorem genuine_poisson_horizon_scale_upper {n : ℕ} (hn : 2≤n) {h : ℝ} (hh : 0<h) (hh1 : h≤1) :
    ENNReal.ofReal h * genuinePoissonUnrestrictedValue hn h ≤ genuinePoissonUnrestrictedValue hn 1 := by
  let F := genuinePoissonUnrestrictedValue hn h
  unfold genuinePoissonUnrestrictedValue
  change ENNReal.ofReal h * F ≤ _
  apply le_iInf
  intro A
  apply le_iInf
  intro ha
  obtain ⟨hs,H⟩ := horizonScaledRule_admissible_and_spend hn hh hh1 A ha
  exact (mul_le_mul_left' (iInf_le_of_le (horizonScaledRule h A) (iInf_le _ hs)) _).trans_eq H

theorem genuine_poisson_lower_value_comparison {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {h M B : ℝ} (hh : 0<h) (hh1 : h≤1) (hM : 0<M) (hB : 0≤B) :
    ENNReal.ofReal h * ENNReal.ofReal (genuinePoissonAuxValue K n h M B) ≤
      ENNReal.ofReal (1+B/M) * genuinePoissonUnrestrictedValue hn 1 := by
  calc
    _ ≤ ENNReal.ofReal h * (ENNReal.ofReal (1+B/M) * genuinePoissonUnrestrictedValue hn h) :=
      mul_le_mul_left' (genuine_poisson_lower_value_same_horizon hn hK hh hh1 hM hB) _
    _ = ENNReal.ofReal (1+B/M) * (ENNReal.ofReal h * genuinePoissonUnrestrictedValue hn h) :=
      mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_left' (genuine_poisson_horizon_scale_upper hn hh hh1) _

#print axioms horizonScaledRule_admissible_and_spend
#print axioms genuine_poisson_lower_value_comparison
end AABFluid
