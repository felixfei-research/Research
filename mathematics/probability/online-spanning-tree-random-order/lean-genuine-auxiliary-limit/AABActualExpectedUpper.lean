import AABActualCostTail

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1500000
variable {n : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem actual_good_event (K : ℕ) (hK : 1 ≤ K) {M h : ℝ}
    (hM : 0 ≤ M) (hh0 : 0 ≤ h) (hh : h < 1)
    (hn : 0 < n) (hMn : M ≤ n) (D : Decision n) (hD : ∀ e, Measurable (D e))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Bad : Set (OfferSample (CompleteEdge n)),
      (genuineMarkedArrival (CompleteEdge n)).real Bad ≤ genuineBadBound K n M ε ∧
      ∀ u ∉ Bad,
        (∀ t ∈ Set.Icc 0 h, ∀ U V : Finset (Fin n),
          |unseenCount t (cutEdges U V) u - (1-t)*(cutEdges U V).card| ≤ cutTolerance n) ∧
        (∀ t ∈ Set.Icc 0 h, ∀ k : Fin K, ‖stateNoise K M D k t u‖ ≤ ε) ∧
        ‖genuinePaidNoise K M D h u‖ ≤ ε := by
  let μ := genuineMarkedArrival (CompleteEdge n)
  let Cut : Set (OfferSample (CompleteEdge n)) := {u | ∃ t ∈ Set.Icc (0:ℝ) 1,
    ∃ U V : Finset (Fin n), cutTolerance n ≤
      |unseenCount t (cutEdges U V) u-(1-t)*(cutEdges U V).card|}
  let St (k : Fin K) : Set (OfferSample (CompleteEdge n)) :=
    {u | ∃ t ∈ Set.Icc 0 h, ε < ‖stateNoise K M D k t u‖}
  let Paid : Set (OfferSample (CompleteEdge n)) :=
    {u | ∃ t ∈ Set.Icc 0 h, ε < ‖genuinePaidNoise K M D t u‖}
  let Bad : Set (OfferSample (CompleteEdge n)) := Cut ∪ ((⋃ k,St k) ∪ Paid)
  have hsq : 0 < ε^2 := sq_pos_of_pos hε
  have convert_bound {s : Set (OfferSample (CompleteEdge n))} {r : ℝ} (hr : 0 ≤ r)
      (H : ENNReal.ofReal (ε^2)*μ s ≤ ENNReal.ofReal r) :
      μ.real s ≤ r/ε^2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hsq.le, ENNReal.toReal_ofReal hr] at h
    exact (le_div_iff₀ hsq).mpr (by simpa [Measure.real,mul_comm] using h)
  have h1 (k : Fin K) : μ.real (St k) ≤ (4*M/n)/ε^2 :=
    convert_bound (by positivity) (actual_virtual_state_noise_uniform K hK hh0 hh hn M hM hMn D hD k ε hε)
  have h2 : μ.real Paid ≤ (M^2*M/n)/ε^2 :=
    convert_bound (by positivity) (genuine_paid_noise_uniform K hM hMn hh0 hh hn D hD ε hε)
  have h3 : μ.real Cut ≤ 2*(4:ℝ)^n*((n:ℝ)^2+1)*Real.exp (-8*n) :=
    actual_complete_graph_unseen_cuts_uniform n hn
  have hBad : μ.real Bad ≤ genuineBadBound K n M ε := by
    have hs : μ.real (⋃ k,St k) ≤ (K:ℝ)*((4*M/n)/ε^2) := by
      refine (measureReal_iUnion_fintype_le St).trans ?_
      simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => h1 k))
    calc
      _ ≤ 2*(4:ℝ)^n*((n:ℝ)^2+1)*Real.exp (-8*n) +
          ((K:ℝ)*((4*M/n)/ε^2)+(M^2*M/n)/ε^2) :=
        (measureReal_union_le Cut _).trans (add_le_add h3
          ((measureReal_union_le _ _).trans (add_le_add hs h2)))
      _ = _ := by simp [genuineBadBound,add_div,mul_div_assoc]

  refine ⟨Bad,hBad,?_⟩
  intro u hu
  refine ⟨?_,?_,?_⟩
  · intro t ht U V
    exact (lt_of_not_ge (fun h => hu (Or.inl ⟨t,⟨ht.1,ht.2.trans hh.le⟩,U,V,h⟩))).le
  · intro t ht k
    exact le_of_not_gt (fun h => hu (Or.inr (Or.inl (mem_iUnion.mpr ⟨k,t,ht,h⟩))))
  · exact le_of_not_gt (fun hf => hu (Or.inr (Or.inr ⟨h,⟨hh0,le_rfl⟩,hf⟩)))

theorem genuinePaidNoise_sq_integrable (K : ℕ) {M h : ℝ} (hM : 0 ≤ M)
    (hh0 : 0 ≤ h) (hh : h < 1) (D : Decision n) (hD : ∀ e, Measurable (D e)) :
    Integrable (fun u => (genuinePaidNoise K M D h u)^2) (genuineMarkedArrival (CompleteEdge n)) := by
  let F := genuinePaidScore K M D
  have he (u : OfferSample (CompleteEdge n)) :
      genuinePaidNoise K M D h u = replayTerminalError h F u := by
    unfold genuinePaidNoise genuinePaidTotal replayTerminalError windowVolume F
    rw [integral_congr_ae (replayRate_weak_ae (volume.restrict (Set.Ioc 0 h))
      (genuinePaidScore K M D) u)]
  simp_rw [he]
  have hm := (replayTerminalError_measurable h F (genuinePaidScore_measurable K M D hD)).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((replayLeftBound (CompleteEdge n) h (M/n))^2) (ae_of_all _ fun u => ?_)
  rw [norm_pow]
  have hb := replayTerminalError_norm_le h hh0 hh F _ (div_nonneg hM (Nat.cast_nonneg n))
    (genuinePaidScore_bounds K M D hM).1 u
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem threshold_expected_upper_quantitative (K : ℕ) (hK : 1 ≤ K) {M h A : ℝ}
    (hM : 0 ≤ M) (hh0 : 0 ≤ h) (hh : h < 1) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (hn : 0 < n) (hMn : M ≤ n)
      (c : ℝ → Rates K) (hc : isControl M c) (z : ℝ → State K) (hz : Solution h c z)
      (ε : ℝ) (hε : 0 < ε),
      (∫ u,genuineCostCore K M h A (deterministicThresholdDecision K c) u
          ∂genuineMarkedArrival (CompleteEdge n)) ≤ actualCost h A c z +
        C*(ε+(cutTolerance n+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)) +
        (h*(M^2/(1-h))+A)*genuineBadBound K n M ε + ε + (M^2*M/n)/ε := by
  obtain ⟨C,hC,hPath⟩ := deterministic_threshold_pathwise_upper K hK hM hh0 hh hA
  refine ⟨C,hC,?_⟩
  intro n hn hMn c hc z hz ε hε
  let D : Decision n := deterministicThresholdDecision K c
  have hD := deterministicThresholdDecision_measurable (n:=n) c hc.1
  let μ := genuineMarkedArrival (CompleteEdge n)
  let Cost := genuineCostCore K M h A D
  let B := h*(M^2/(1-h))+A
  let Error := C*(ε+(cutTolerance n+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2))
  let J := actualCost h A c z
  have hB : 0 ≤ B := add_nonneg
    (mul_nonneg hh0 (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hh.le))) hA
  have htol : 0 ≤ cutTolerance n := by unfold cutTolerance; positivity
  have hError : 0 ≤ Error := by
    unfold Error
    exact mul_nonneg hC (add_nonneg hε.le (div_nonneg (add_nonneg htol (by positivity))
      (mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg _))))
  have hJ : 0 ≤ J := by
    unfold J actualCost terminal running
    exact add_nonneg (intervalIntegral.integral_nonneg hh0 (fun t ht =>
      add_nonneg (sum_nonneg (fun i _ => sum_nonneg (fun j _ => div_nonneg
        (mul_nonneg (pairRate_nonneg (hz.feasible_path t ht) i j) (sq_nonneg _)) (by norm_num))))
        (sum_nonneg (fun i _ => div_nonneg (mul_nonneg
          (giantRate_nonneg (hz.feasible_path t ht) i) (sq_nonneg _)) (by norm_num)))))
      (mul_nonneg hA (sum_nonneg (fun i _ => (hz.feasible_path h ⟨hh0,le_rfl⟩).1 i)))
  obtain ⟨Bad,hBad,hGood⟩ := actual_good_event K hK hM hh0 hh hn hMn D hD ε hε
  let S := toMeasurable μ Bad
  have hSm : MeasurableSet S := measurableSet_toMeasurable ..
  have hSS : Bad ⊆ S := subset_toMeasurable ..
  let f (u : OfferSample (CompleteEdge n)) := (genuinePaidNoise K M D h u)^2/ε
  have hf0 (u : OfferSample (CompleteEdge n)) : 0 ≤ f u := div_nonneg (sq_nonneg _) hε.le
  have hFI : Integrable f μ := (genuinePaidNoise_sq_integrable K hM hh0 hh D hD).div_const ε
  have hFB : (∫ u,f u ∂μ) ≤ (M^2*M/n)/ε := by
    unfold f
    rw [integral_div]
    exact div_le_div_of_nonneg_right (genuinePaidNoise_L2 K hM hMn hn hh0 hh D hD) hε.le
  have hSmu : μ.real S ≤ genuineBadBound K n M ε := by
    simpa [S,Measure.real,measure_toMeasurable] using hBad
  let g := S.indicator (fun _ => B)
  have hg : Integrable g μ := (integrable_const B).indicator hSm
  have hGB : (∫ u,g u ∂μ) ≤ B*genuineBadBound K n M ε := by
    unfold g
    rw [integral_indicator hSm,integral_const,smul_eq_mul]
    simp only [Measure.real,Measure.restrict_apply_univ]
    exact mul_le_mul_of_nonneg_right hSmu hB |>.trans_eq (mul_comm _ _)
  have hDom (u : OfferSample (CompleteEdge n)) : Cost u ≤ (J+Error)+g u+ε+f u := by
    by_cases hu : u ∈ S
    · have hall := genuineCostCore_global_upper K hM hMn hn hh0 hh hA D hD u
      have hnoise : ‖genuinePaidNoise K M D h u‖ ≤ ε+f u := by
        let x := genuinePaidNoise K M D h u
        have hx : ‖x‖^2 = x^2 := by simp [Real.norm_eq_abs,sq_abs]
        have hbound : ‖x‖ ≤ (ε^2+x^2)/ε :=
          (le_div_iff₀ hε).mpr (by nlinarith only [sq_nonneg (‖x‖-ε),hx])
        refine hbound.trans_eq ?_
        change (ε^2+x^2)/ε = ε+x^2/ε
        field_simp [hε.ne']

      have hG : g u = B := Set.indicator_of_mem hu _
      change Cost u ≤ B+‖genuinePaidNoise K M D h u‖ at hall
      linarith only [hall,hnoise,hG,hJ,hError]
    · obtain ⟨hcut,hstate,hpaid⟩ := hGood u (fun hbad => hu (hSS hbad))
      have hU := hPath hn hMn c hc z hz u htol hε.le hcut hstate hpaid
      have hG : g u = 0 := Set.indicator_of_notMem hu _
      change Cost u ≤ J+Error at hU
      linarith only [hU,hG,hε,hf0 u]
  have hi : (∫ u,Cost u ∂μ) ≤ ∫ u,(J+Error)+g u+ε+f u ∂μ :=
    integral_mono (genuineCostCore_integrable K hM h hA D hD hn)
    ((((integrable_const (J+Error)).add hg).add (integrable_const ε)).add hFI) hDom
  have hI0 : Integrable (fun u => J+Error+g u) μ := (integrable_const (J+Error)).add hg
  have hI1 : Integrable (fun u => J+Error+g u+ε) μ := hI0.add (integrable_const ε)
  rw [integral_add hI1 hFI, integral_add hI0 (integrable_const ε),
    integral_add (integrable_const (J+Error)) hg] at hi

  simp only [integral_const,measureReal_univ_eq_one,one_smul] at hi
  change (∫ u,Cost u ∂μ) ≤ J+Error+B*genuineBadBound K n M ε+ε+(M^2*M/n)/ε
  linarith only [hi,hGB,hFB]

#print axioms threshold_expected_upper_quantitative
