import AABPoissonCombinedAccounting
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1400000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤

theorem strictMarkedHistory_perm_early {n k : ℕ} (x : Fin k→CheapPhysicalOffer n)
    (σ : Equiv.Perm (Fin k)) (h : ℝ) :
    strictMarkedHistory Prod.fst (x ∘ σ) h = strictMarkedHistory Prod.fst x h := by
  ext z
  simp only [strictMarkedHistory,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
    Function.comp_apply]
  exact ⟨fun ⟨i,hi,he⟩ => ⟨σ i,hi,he⟩,fun ⟨i,hi,he⟩ =>
    ⟨σ.symm i,by simpa using hi,by simpa using he⟩⟩

theorem genuinePoissonAuxCost_perm_early {n k : ℕ} (K : ℕ) (h M a : ℝ) (A : PoissonVirtualRule n)
    (x : Fin k→CheapPhysicalOffer n) (σ : Equiv.Perm (Fin k)) :
    genuinePoissonAuxCost K h M a A ⟨k,x ∘ σ⟩ = genuinePoissonAuxCost K h M a A ⟨k,x⟩ := by
  unfold genuinePoissonAuxCost poissonPaid
  dsimp only
  simp_rw [strictMarkedHistory_perm_early]
  congr 1
  exact Equiv.sum_comp σ (fun i => poissonPriceScore K M A (x i) (strictMarkedHistory Prod.fst x (x i).1))

theorem genuinePoissonAuxCost_nonnegative {n : ℕ} (hn : 0<n) {a M : ℝ} (ha : 0≤a) (hM : 0≤M)
    (K : ℕ) (h : ℝ) (A : PoissonVirtualRule n) (s : PoissonRectangleSample (CheapPhysicalOffer n)) :
    0≤genuinePoissonAuxCost K h M a A s := by
  let b := actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 h)
  have H : 1≤virtualComponentCount b := by
    apply Finset.card_pos.mpr
    let v : Fin n := ⟨0,hn⟩
    refine ⟨b v,?_⟩
    simp only [virtualComponentCount,Finset.mem_filter,Finset.mem_univ,true_and]
    apply Finset.card_pos.mpr
    exact ⟨v,by simp [blockMembers]⟩
  have H' : (1:ℝ)≤virtualComponentCount b := by exact_mod_cast H
  have HP : 0≤poissonPaid K M A s := Finset.sum_nonneg fun i _ => (poissonPriceScore_range K hM A _ _).1
  exact add_nonneg HP (div_nonneg (mul_nonneg ha (sub_nonneg.mpr H')) (by positivity))

theorem genuinePoissonAuxCost_integrable_early {n : ℕ} (hn : 2≤n) {h M a : ℝ}
    (hh : 0<h) (hM : 0<M) (ha : 0≤a) (K : ℕ) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) :
    Integrable (genuinePoissonAuxCost K h M a A) (poissonAuxLaw n h M) := by
  haveI := cheapPhysicalClockFirstLaw_probability hn hh hM
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hm : Measurable (genuinePoissonAuxCost K h M a A) :=
    (poissonPaid_measurable K M A hA).add (genuinePoissonAuxPenalty_measurable K h a A hA)
  apply poissonRectangleLaw_integrable_of_quadratic _ _ _ hm (B:=M/n+a) (by positivity)
  intro k x
  let b := actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst x h)
  have H : virtualComponentCount b ≤ n+1 := by
    unfold virtualComponentCount
    exact (Finset.card_le_univ _).trans_eq (by simp)
  have H' : (virtualComponentCount b:ℝ)≤ (n:ℝ)+1 := by exact_mod_cast H
  have HP : poissonPaid K M A ⟨k,x⟩ ≤ (k:ℝ)*(M/n) := by
    unfold poissonPaid
    exact (Finset.sum_le_sum (fun _ _ => (poissonPriceScore_range K hM.le A _ _).2)).trans_eq (by simp)
  rw [Real.norm_eq_abs,abs_of_nonneg (genuinePoissonAuxCost_nonnegative (by omega) ha hM.le K h A _)]
  change poissonPaid K M A ⟨k,x⟩ + a*((virtualComponentCount b:ℝ)-1)/n ≤ _
  have HE : a*((virtualComponentCount b:ℝ)-1)/n ≤ a := by
    apply (div_le_iff₀ hn').mpr
    exact mul_le_mul_of_nonneg_left (by linarith) ha
  have HH : (k:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith [sq_nonneg (k:ℝ)]
  have HH' : (1:ℝ)≤((k:ℝ)+1)^2 := by nlinarith [sq_nonneg (k:ℝ)]
  exact (add_le_add HP HE).trans (by
    rw [add_mul]
    exact add_le_add (by simpa [mul_comm] using mul_le_mul_of_nonneg_left HH (by positivity : 0≤M/n))
      (by simpa using mul_le_mul_of_nonneg_left HH' ha))

theorem auxiliary_physical_clock_distinct {n : ℕ} (hn : 2≤n) {h M : ℝ} (hh : 0<h) (hM : 0<M) :
    ∀ᵐ q ∂poissonAuxLaw n h M, Injective (Prod.fst ∘ q.2) := by
  let μ := cheapPhysicalClockFirstLaw n h M
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  letI : IsProbabilityMeasure μ := cheapPhysicalClockFirstLaw_probability hn hh hM
  letI : NoAtoms (μ.map Prod.fst) := physical_clockFirst_noAtoms hh.le hM.le
  change ∀ᵐ q ∂poissonRectangleLaw (cheapPoissonRate n h M) μ, _
  rw [poissonRectangleLaw]
  refine (Measure.ae_sum_iff.mpr fun k => Measure.ae_smul_measure ?_ _)
  exact (ae_map_iff (poissonRectangleSigma_inclusion_measurable k).aemeasurable
    (by
      change MeasurableSet {q : PoissonRectangleSample (CheapPhysicalOffer n) | Injective (Prod.fst ∘ q.2)}
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro m
      change MeasurableSet {q : Fin m→CheapPhysicalOffer n | Injective (Prod.fst ∘ q)}
      simp only [Injective,Set.setOf_forall]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      by_cases h : i=j
      · simp [h]
      · simp only [h,imp_false]
        exact (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i))
          (measurable_fst.comp (measurable_pi_apply j))).compl)).mpr
    (iid_clock_no_ties μ measurable_fst k)

theorem actual_combined_early_cost_expectation {n : ℕ} (hn : 2≤n) {h M a : ℝ}
    (hh : 0<h) (hh1 : h<1) (hM : 0<M) (ha : 0≤a) (K : ℕ) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hd : Measurable D)
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s) :
    (∫⁻ p, ENNReal.ofReal (genuinePoissonAuxCost K h M a A
      (D (earlyCheapHistoryCount h M code hc (poissonStrictPastCounts h p)))) ∂unboundedPoissonTapeLaw n hn) =
      ENNReal.ofReal (poissonAuxExpected K h M a A) := by
  let P := unboundedPoissonTapeLaw n hn
  let Q := poissonAuxLaw n h M
  let c := genuinePoissonAuxCost K h M a A
  let F := D ∘ earlyCheapHistoryCount h M code hc ∘ poissonStrictPastCounts h
  let J := D ∘ tapeCountCode code
  have hF : Measurable F := hd.comp ((earlyCheapHistoryCount_measurable h M hc).comp
    (poissonStrictPastCounts_measurable h))
  have hJ : Measurable J := hd.comp (tapeCountCode_measurable hc)
  have hcm : Measurable c :=
    (poissonPaid_measurable K M A hA).add (genuinePoissonAuxPenalty_measurable K h a A hA)
  have he := actual_combined_early_snapshot_law hn hh hh1 hM hc D hd
  change (∫⁻ p,ENNReal.ofReal (c (F p)) ∂P) = ENNReal.ofReal (∫ p,c p ∂Q)
  calc
    _ = ∫⁻ x,ENNReal.ofReal (c x) ∂P.map F := (lintegral_map hcm.ennreal_ofReal hF).symm
    _ = ∫⁻ x,ENNReal.ofReal (c x) ∂Q.map J := by rw [he]
    _ = ∫⁻ x,ENNReal.ofReal (c (J x)) ∂Q := lintegral_map hcm.ennreal_ofReal hJ
    _ = ∫⁻ x,ENNReal.ofReal (c x) ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [auxiliary_physical_clock_distinct hn hh hM] with p hp
      unfold J Function.comp
      rw [decoded_count_code_matches_sorted_tape hD p hp]
      exact congrArg ENNReal.ofReal (genuinePoissonAuxCost_perm_early K h M a A _ _)
    _ = _ := (ofReal_integral_eq_lintegral_ofReal (genuinePoissonAuxCost_integrable_early hn hh hM ha K A hA)
      (ae_of_all _ fun p => genuinePoissonAuxCost_nonnegative (by omega) ha hM.le K h A p)).symm

theorem genuine_poisson_upper_policy_comparison {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {η M : ℝ} (hη : 0<η) (hη1 : η<1) (hM : 0<M)
    (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A) :
    genuinePoissonUnrestrictedValue hn 1 ≤
      ENNReal.ofReal (poissonAuxExpected K (1-η) M (4/η) A) + ENNReal.ofReal ((4/η)/K) := by
  let h := 1-η
  let a := 4/η
  have hh : 0<h := by dsimp [h]; linarith
  have hh1 : h<1 := by dsimp [h]; linarith
  have ha : 0<a := by dsimp [a]; positivity
  haveI : StandardBorelSpace (CheapPhysicalOffer n) := inferInstance
  obtain ⟨code,hc,hci⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
    (α:=CheapPhysicalOffer n)
  obtain ⟨D,hd,hD⟩ := count_code_measurable_ordered_reconstruction hc hci (c:=Prod.fst) measurable_fst
  let E := D ∘ earlyCheapHistoryCount h M code hc
  let G := decodedCheapGraph K h M A ∘ E
  let P := unboundedPoissonTapeLaw n hn
  letI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  let B := actualCombinedPoissonRule K η M A hA code hc D hd
  have hG : Measurable G := (decodedCheapGraph_measurable K h M A hA).comp
    (hd.comp (earlyCheapHistoryCount_measurable h M hc))
  obtain ⟨hAd,hs⟩ := actual_combined_poisson_admissible_and_spend hn hK hη hη1 M A hA hc hd hD
  change unrestrictedAdmissible hn 1 B at hAd
  have hSpend := (iInf_le (fun B : PoissonCountCausalRule n =>
    ⨅ (_ : unrestrictedAdmissible hn 1 B),∫⁻ p,unrestrictedSpend 1 B p ∂P) B).trans
      (iInf_le (fun _ : unrestrictedAdmissible hn 1 B => ∫⁻ p,unrestrictedSpend 1 B p ∂P) hAd)
  let S (p : UnboundedPoissonTape n) := E (poissonStrictPastCounts h p)
  let F (p : UnboundedPoissonTape n) := ENNReal.ofReal (poissonPaid K M A (S p))
  let W (p : UnboundedPoissonTape n) := ⨆ k : ℕ, ENNReal.ofReal
    (physicalRepairObservedOutcome η code hc D G (k+1) p).2
  let R (p : UnboundedPoissonTape n) := ENNReal.ofReal
    (4*((components (G (poissonStrictPastCounts h p))-1:ℕ):ℝ)/(n*η))
  let C (p : UnboundedPoissonTape n) := ENNReal.ofReal (genuinePoissonAuxCost K h M a A (S p))
  have hF : Measurable F := (((poissonPaid_measurable K M A hA).comp
    ((hd.comp (earlyCheapHistoryCount_measurable h M hc)).comp
      (poissonStrictPastCounts_measurable h))).ennreal_ofReal)
  have hW (k : ℕ) : Measurable (fun p : UnboundedPoissonTape n =>
      ENNReal.ofReal (physicalRepairObservedOutcome η code hc D G (k+1) p).2) :=
    (measurable_snd.comp (physicalRepairObservedOutcome_measurable η hc hd hG _)).ennreal_ofReal
  have hWm : Measurable W := Measurable.iSup hW
  have hforest : ∀ᵐ p ∂P,(G (poissonStrictPastCounts h p)).IsAcyclic :=
    actual_combined_early_snapshot_is_forest_ae hn hK h M A hc D hD
  have hR : (∫⁻ p,W p ∂P)≤∫⁻ p,R p ∂P :=
    physical_repair_expected_residual hn hη hη1 hc hd hD hG hforest
  have hCE : (∫⁻ p,C p ∂P)=ENNReal.ofReal (poissonAuxExpected K h M a A) :=
    actual_combined_early_cost_expectation hn hh hh1 hM ha.le K A hA hc hd hD
  have hPoint : ∀ᵐ p ∂P,F p+R p ≤ C p+ENNReal.ofReal (a/K) := by
    filter_upwards [unbounded_poisson_global_clock_distinct hn] with p hp
    let s := actualCheapPastTape h M h p
    let σ := Tuple.sort (Prod.fst ∘ s.2)
    have HS : S p=⟨s.1,s.2 ∘ σ⟩ := actual_combined_early_snapshot_eventwise h M h p hc D hD hp
    have hmono : StrictMono (Prod.fst ∘ (S p).2) := by
      rw [HS]
      exact (Tuple.monotone_sort (Prod.fst ∘ s.2)).strictMono_of_injective
        ((actualCheapPastAtom_distinct hp).comp ((Fintype.equivFin _).symm.injective.comp σ.injective))
    have hmarks : ∀ i : Fin (S p).1,(S p).2 i∈earlyCheapRegion n h M := by
      rw [HS]
      intro i
      exact ((Fintype.equivFin (actualCheapPastIndex h M h p)).symm (σ i)).2.property.1
    have Hr := (decodedCheapGraph_forest_and_residual hK h M A (S p) hmarks hmono).2
    let Z := G (poissonStrictPastCounts h p)
    let L := (List.ofFn (S p).2).toFinset
    have Hhist : strictMarkedHistory Prod.fst (S p).2 h=L := by
      ext w
      simp only [strictMarkedHistory,L,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
        List.mem_toFinset,List.mem_ofFn]
      exact ⟨fun ⟨i,_,he⟩ => ⟨i,he⟩,fun ⟨i,he⟩ => ⟨i,(hmarks i).1,he⟩⟩
    have hn0 : 0<n := by omega
    letI : Nonempty Z.ConnectedComponent := ⟨Z.connectedComponentMk ⟨0,hn0⟩⟩
    have hZ : 0<components Z := Nat.card_pos
    have hn' : (0:ℝ)<n := by exact_mod_cast hn0
    have hk' : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
    have hK' : (n:ℝ)/(K+1:ℕ) ≤ (n:ℝ)/K :=
      div_le_div_of_nonneg_left hn'.le hk' (by exact_mod_cast (show K≤K+1 by omega))
    have hR0 : (4:ℝ)*((components Z-1:ℕ):ℝ)/(n*η) ≤
      a*((virtualComponentCount (actualPoissonVirtualReplay K A L):ℝ)-1)/n + a/K := by
      have hb : ((components Z-1:ℕ):ℝ) ≤
        (virtualComponentCount (actualPoissonVirtualReplay K A L):ℝ)-1 + n/K := by
        rw [Nat.cast_sub (by omega : 1≤components Z),Nat.cast_one]
        exact Hr.trans (add_le_add_left hK' _)
      calc
        _ = (a/n)*((components Z-1:ℕ):ℝ) := by unfold a; ring
        _ ≤ (a/n)*((virtualComponentCount (actualPoissonVirtualReplay K A L):ℝ)-1+n/K) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by field_simp
    have HF0 : 0≤poissonPaid K M A (S p) :=
      Finset.sum_nonneg fun i _ => (poissonPriceScore_range K hM.le A _ _).1
    have HC0 : 0≤genuinePoissonAuxCost K h M a A (S p) :=
      genuinePoissonAuxCost_nonnegative hn0 ha.le hM.le K h A _
    change ENNReal.ofReal (poissonPaid K M A (S p)) +
      ENNReal.ofReal (4*((components Z-1:ℕ):ℝ)/(n*η)) ≤
      ENNReal.ofReal (genuinePoissonAuxCost K h M a A (S p)) + ENNReal.ofReal (a/K)
    rw [← ENNReal.ofReal_add HF0 (by positivity),← ENNReal.ofReal_add HC0 (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold genuinePoissonAuxCost
    rw [Hhist]
    linarith only [hR0]
  refine hSpend.trans ?_
  change (∫⁻ p,unrestrictedSpend 1 B p ∂P) ≤ _
  calc
    _ = ∫⁻ p,F p+W p ∂P := lintegral_congr_ae hs
    _ = (∫⁻ p,F p ∂P) + ∫⁻ p,W p ∂P := lintegral_add_left hF _
    _ ≤ (∫⁻ p,F p ∂P) + ∫⁻ p,R p ∂P := add_le_add_left hR _
    _ = ∫⁻ p,F p+R p ∂P := (lintegral_add_left hF _).symm
    _ ≤ ∫⁻ p,C p+ENNReal.ofReal (a/K) ∂P := lintegral_mono_ae hPoint
    _ = _ := by rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,hCE]

theorem genuine_poisson_upper_value_comparison {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {η M : ℝ} (hη : 0<η) (hη1 : η<1) (hM : 0<M) :
    genuinePoissonUnrestrictedValue hn 1 ≤
      ENNReal.ofReal (genuinePoissonAuxValue K n (1-η) M (4/η)) + ENNReal.ofReal ((4/η)/K) := by
  let S := genuinePoissonAuxCosts K n (1-η) M (4/η)
  have HS := genuinePoissonAuxCosts_valid hn K hK (h:=(1-η)) (M:=M) (A:=4/η)
    (by linarith) hM (by positivity)
  have HH (x : ℝ) (hx : x∈S) : genuinePoissonUnrestrictedValue hn 1 ≤
      ENNReal.ofReal x + ENNReal.ofReal ((4/η)/K) := by
    obtain ⟨A,hA,rfl⟩ := hx
    exact genuine_poisson_upper_policy_comparison hn hK hη hη1 hM A hA
  have HC : Continuous (fun x : ℝ => ENNReal.ofReal x + ENNReal.ofReal ((4/η)/K)) :=
    ENNReal.continuous_ofReal.add continuous_const
  have hS : sInf S ∈ closure S := csInf_mem_closure HS.1 HS.2
  exact (isClosed_le continuous_const HC).closure_subset_iff.mpr HH hS

#print axioms genuine_poisson_upper_value_comparison
#print axioms actual_combined_early_cost_expectation
#print axioms genuinePoissonAuxCost_integrable_early
#print axioms genuinePoissonAuxCost_perm_early
end AABFluid
