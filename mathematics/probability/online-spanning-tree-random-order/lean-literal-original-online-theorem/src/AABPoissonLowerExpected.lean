import AABPoissonLowerProduct
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1500000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
attribute [local irreducible] genuinePoissonAuxCost lowerSeededVirtualRule unrestrictedSpend

theorem genuine_poisson_lower_policy_same_horizon {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {h M B : ℝ} (hh : 0<h) (hh1 : h≤1) (hM : 0<M) (hB : 0≤B)
    (A : PoissonCountCausalRule n) (ha : unrestrictedAdmissible hn h A) :
    ENNReal.ofReal (genuinePoissonAuxValue K n h M B) ≤
      ENNReal.ofReal (1+B/M) * (∫⁻ p, unrestrictedSpend h A p ∂unboundedPoissonTapeLaw n hn) := by
  let P := unboundedPoissonTapeLaw n hn
  let Q := poissonAuxLaw n h M
  let S := poissonPriceSplitCounts (n:=n) (M/n) 1
  let ρ := P.map S
  let R := (PoissonHistoryQuery n → ℕ)
  let U := PoissonRectangleSample (CheapPhysicalOffer n)
  let c (p : R × U) := ENNReal.ofReal (genuinePoissonAuxCost K h M B (lowerSeededVirtualRule A p.1) p.2)
  have hcm : Measurable c := (lowerSeededCost_joint_measurable A K h M B).ennreal_ofReal
  have hS : Measurable S := poissonPriceSplitCounts_measurable _ _
  haveI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hS.aemeasurable
  haveI : IsProbabilityMeasure Q := poissonAuxLaw_probability hn hh hM
  haveI : StandardBorelSpace (CheapPhysicalOffer n) := inferInstance
  obtain ⟨code,hc,hci⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
    (α:=CheapPhysicalOffer n)
  obtain ⟨D,hd,hD⟩ := count_code_measurable_ordered_reconstruction hc hci (c:=Prod.fst) measurable_fst
  let F := D ∘ physicalCountsToCode hc ∘ lowerCheapCount h M ∘ poissonPriceSplitCounts (M/n) 0
  let J := D ∘ tapeCountCode code
  have hB' : Measurable (physicalCountsToCode hc) :=
    measurable_pi_lambda _ fun a => measurable_pi_apply
      (⟨_,finiteBoolQuerySet_measurable hc a⟩ : PhysicalCountQuery n)
  have hF : Measurable F := hd.comp (hB'.comp ((lowerCheapCount_measurable h M).comp
    (poissonPriceSplitCounts_measurable _ _)))
  have hJ : Measurable J := hd.comp (tapeCountCode_measurable hc)
  have he := actual_lower_decoded_expensive_cheap_product hn hh hh1 hM hc D hd
  have hp : (∫⁻ p,c p ∂ρ.prod Q) ≤ ENNReal.ofReal (1+B/M) * (∫⁻ p, unrestrictedSpend h A p ∂P) := by
    calc
      _ = ∫⁻ (p : R × U), c (p.1,J p.2) ∂ρ.prod Q := by
        apply lintegral_congr_ae
        have H := (measurePreserving_snd (μ:=ρ) (ν:=Q)).quasiMeasurePreserving.ae
          (auxiliary_physical_clock_distinct hn hh hM)
        filter_upwards [H] with p hp
        change c p = c (p.1,J p.2)
        unfold c J Function.comp
        rw [decoded_count_code_matches_sorted_tape hD p.2 hp,
           genuinePoissonAuxCost_perm_early]
      _ = ∫⁻ p,c p ∂ρ.prod (Q.map J) := by
        have H := Measure.map_prod_map ρ Q (measurable_id : Measurable (id : R → R)) hJ
        rw [Measure.map_id] at H
        rw [H]
        exact (lintegral_map hcm (measurable_id.prodMap hJ)).symm
      _ = ∫⁻ p,c (S p,F p) ∂P := by
        change _ = _
        rw [← he]
        exact lintegral_map hcm (hS.prodMk hF)
      _ ≤ ∫⁻ p, ENNReal.ofReal (1+B/M)*unrestrictedSpend h A p ∂P := by
        apply lintegral_mono_ae
        filter_upwards [unbounded_poisson_global_clock_distinct hn,unboundedPoissonTape_shifted_support hn,ha]
          with p hz hs htree
        have Hs (j : ℕ) (i : Fin (p j).1) : ((p j).2 i).2.2 ∈ Set.Ioc (0:ℝ) 1 := by
          have hx := (hs j i).2
          change (j:ℝ)< (j:ℝ)+((p j).2 i).2.2 ∧ (j:ℝ)+((p j).2 i).2.2≤(j:ℝ)+1 at hx
          exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
        have hn' : unrestrictedNumber h A p ≠ ∞ := by rw [htree.2]; exact ENNReal.natCast_ne_top _
        change ENNReal.ofReal (genuinePoissonAuxCost K h M B
          (lowerSeededVirtualRule A (S p)) (F p)) ≤ _
        dsimp only [F]
        rw [lower_seeded_decoded_equals_sorted_actual h M p (fun j i => (Hs j i).1) hz hc D hD,
          genuinePoissonAuxCost_perm_early]
        exact actual_aux_lower_pathwise_against_unrestricted hn hK A hM hB p Hs hz htree.1 hn'
      _ = _ := lintegral_const_mul _ (unrestrictedSpend_measurable hn h A)
  refine le_trans ?_ hp
  rw [lintegral_prod _ hcm.aemeasurable]
  calc
    _ = ∫⁻ (_ : R), ENNReal.ofReal (genuinePoissonAuxValue K n h M B) ∂ρ := by rw [lintegral_const,measure_univ,mul_one]
    _ ≤ _ := by
      apply lintegral_mono
      intro seed
      let V := lowerSeededVirtualRule A seed
      have hV := lowerSeededVirtualRule_tape_measurable A seed
      have hI := genuinePoissonAuxCost_integrable_early hn hh hM hB K V hV
      have hd' := (genuinePoissonAuxCosts_valid hn K hK hh hM hB).2
      have H : genuinePoissonAuxValue K n h M B ≤ poissonAuxExpected K h M B V :=
        csInf_le hd' ⟨V,hV,rfl⟩
      change _ ≤ ∫⁻ t,ENNReal.ofReal (genuinePoissonAuxCost K h M B V t) ∂Q
      rw [← ofReal_integral_eq_lintegral_ofReal hI
        (ae_of_all _ fun t => genuinePoissonAuxCost_nonnegative (by omega) hB hM.le K h V t)]
      exact ENNReal.ofReal_le_ofReal H

theorem genuine_poisson_lower_value_same_horizon {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {h M B : ℝ} (hh : 0<h) (hh1 : h≤1) (hM : 0<M) (hB : 0≤B) :
    ENNReal.ofReal (genuinePoissonAuxValue K n h M B) ≤
      ENNReal.ofReal (1+B/M) * genuinePoissonUnrestrictedValue hn h := by
  have hne : ENNReal.ofReal (1+B/M) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  unfold genuinePoissonUnrestrictedValue
  simp only [ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
  exact le_iInf fun A => le_iInf fun ha => genuine_poisson_lower_policy_same_horizon hn hK hh hh1 hM hB A ha

#print axioms genuine_poisson_lower_policy_same_horizon
#print axioms genuine_poisson_lower_value_same_horizon
end AABFluid
