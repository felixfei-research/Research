import AABActualCostRateCompare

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

theorem strict_inclusive_ae_at_fixed_time (K : ℕ) (M : ℝ) (D : Decision n) (a : ℝ) :
    (fun u => actualVirtualReplay K M D a u) =ᵐ[genuineMarkedArrival (CompleteEdge n)]
      (fun u => inclusiveVirtualReplay K M D a u) := by
  have he (e : CompleteEdge n) :
      ∀ᵐ u ∂genuineMarkedArrival (CompleteEdge n), (u e).1 ≠ a := by
    have hm : MeasurePreserving (fun u : OfferSample (CompleteEdge n) => (u e).1)
        (genuineMarkedArrival (CompleteEdge n)) unitUniform :=
      (measurePreserving_fst (μ:=unitUniform) (ν:=unitUniform)).comp
        (measurePreserving_eval (fun _ : CompleteEdge n => offerLaw) e)
    apply ae_iff.mpr
    have hz := Measure.map_apply (μ:=genuineMarkedArrival (CompleteEdge n)) hm.measurable (measurableSet_singleton a)
    rw [hm.map_eq,unitUniform,Measure.restrict_apply (measurableSet_singleton a)] at hz
    have hZ : (volume : Measure ℝ) ({a} ∩ Set.Icc 0 1) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton a)
    simpa using hz.symm.trans hZ
  filter_upwards [Filter.eventually_all.mpr he] with u hu
  rw [actualVirtualReplay_prefix_advances]
  unfold inclusiveVirtualReplay prefixOfferEdges
  congr 1
  apply List.filter_congr
  intro e _
  have h : (u e).1 < a ↔ (u e).1 ≤ a :=
    ⟨le_of_lt,fun h => lt_of_le_of_ne h (hu e)⟩
  simp [h]

def genuineCostCore (K : ℕ) (M h A : ℝ) (D : Decision n) (u : OfferSample (CompleteEdge n)) : ℝ :=
  genuinePaidTotal K M D h u + terminal A (actualStatePath K M D u h)

theorem genuineCostCore_integrable (K : ℕ) {M : ℝ} (hM : 0 ≤ M) (h : ℝ) {A : ℝ} (hA : 0 ≤ A)
    (D : Decision n) (hD : ∀ e, Measurable (D e)) (hn : 0 < n) :
    Integrable (genuineCostCore K M h A D) (genuineMarkedArrival (CompleteEdge n)) := by
  let F := genuinePaidScore K M D
  let μ := genuineMarkedArrival (CompleteEdge n)
  have pM : 0 ≤ M/(n:ℝ) := div_nonneg hM (Nat.cast_nonneg n)
  have hF e : Integrable (fun u => replayJump h F u e) μ :=
    Integrable.of_bound (replayJump_measurable h F (genuinePaidScore_measurable K M D hD) e).aestronglyMeasurable
      (M/n) (ae_of_all _ (fun u => replayJump_norm_le h F (M/n) pM (genuinePaidScore_bounds K M D hM).1 u e))
  have hPaid : Integrable (genuinePaidTotal K M D h) μ := integrable_finset_sum _ (fun e _ => hF e)
  have hT (b : VirtualPartition n) :
      ‖terminal A (virtualState b K)‖ ≤ A := by
    have hb := virtualState_feasible K b hn
    unfold terminal
    have hpos : 0 ≤ ∑ i, virtualState b K i := sum_nonneg fun i _ => hb.1 i
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hA hpos)]
    refine mul_le_of_le_one_right hA ?_
    refine (sum_le_sum (s:=univ) (fun i _ => ?_)).trans hb.2
    change virtualState b K i ≤ ((i.val+1:ℕ):ℝ)*virtualState b K i
    exact le_mul_of_one_le_left (hb.1 i) (by exact_mod_cast Nat.succ_pos i.val)
  have hTerm' : Integrable (fun u => terminal A (virtualState (actualVirtualReplay K M D h u) K)) μ :=
    Integrable.of_bound ((measurable_of_finite (fun b : VirtualPartition n => terminal A (virtualState b K))).comp
      ((actualVirtualReplay_measurable K M D hD).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable A (ae_of_all _ (fun _ => hT _))
  exact hPaid.add (hTerm'.congr ((strict_inclusive_ae_at_fixed_time K M D h).mono (fun u hu => by
    exact congrArg (fun b : VirtualPartition n => terminal A (virtualState b K)) hu)))

theorem genuineCostCore_nonnegative (K : ℕ) (M h : ℝ) {A : ℝ} (hA : 0 ≤ A)
    (D : Decision n) (u : OfferSample (CompleteEdge n)) (hn : 0 < n) :
    0 ≤ genuineCostCore K M h A D u := by
  apply add_nonneg
  · unfold genuinePaidTotal
    apply Finset.sum_nonneg
    intro e _
    unfold replayJump genuinePaidScore
    split
    · dsimp only
      split
      · rename_i he
        exact mul_nonneg he.2 (by unfold classAcceptedWeight; split <;> norm_num)
      · norm_num
    · norm_num
  · unfold terminal
    exact mul_nonneg hA (Finset.sum_nonneg (fun k _ => (virtualState_feasible K _ hn).1 k))

theorem actual_expected_value_from_bad_events (K : ℕ) {M h A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hn : 0 < n) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (Bad : Set (OfferSample (CompleteEdge n)))
    (b E : ℝ)
    (hp : (genuineMarkedArrival (CompleteEdge n)).real Bad ≤ b)
    (hGood : ∀ u ∉ Bad, continuousValue K h M A - E ≤ genuineCostCore K M h A D u) :
    (continuousValue K h M A-E) * (1-b) ≤
       ∫ u,genuineCostCore K M h A D u ∂genuineMarkedArrival (CompleteEdge n) ∨
       continuousValue K h M A ≤ E := by
  let μ := genuineMarkedArrival (CompleteEdge n)
  let J := continuousValue K h M A
  let C := genuineCostCore K M h A D
  by_cases hJ : J-E ≤ 0
  · exact Or.inr (sub_nonpos.mp hJ)
  left
  let S := toMeasurable μ Bad
  have hm : MeasurableSet S := measurableSet_toMeasurable ..
  have hsub : Bad ⊆ S := subset_toMeasurable ..
  have hμ : μ.real S ≤ b := by
    simpa [S,Measure.real,measure_toMeasurable] using hp
  have hComp : 1-b ≤ μ.real Sᶜ := by
    rw [measureReal_compl hm]
    simpa using sub_le_sub_left hμ (μ.real Set.univ)
  have hDom (u : OfferSample (CompleteEdge n)) :
      Sᶜ.indicator (fun _ => J-E) u ≤ C u := by
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_notMem (not_not_intro hu)]
      exact genuineCostCore_nonnegative K M h hA D u hn
    · rw [Set.indicator_of_mem hu]
      exact hGood u (fun he => hu (hsub he))
  calc
    _ ≤ (J-E)*μ.real Sᶜ := mul_le_mul_of_nonneg_left hComp (le_of_not_ge hJ)
    _ = ∫ u,Sᶜ.indicator (fun _ => J-E) u ∂μ := by
      rw [integral_indicator hm.compl,integral_const,smul_eq_mul]
      simp only [Measure.real,Measure.restrict_apply_univ]
      ring
    _ ≤ _ := integral_mono ((integrable_const (J-E)).indicator hm.compl)
      (genuineCostCore_integrable K hM h hA D hD hn) hDom

#print axioms actual_expected_value_from_bad_events

def cutTolerance (n : ℕ) : ℝ := 2*(n:ℝ)*Real.sqrt n+1

def genuineBadBound (K n : ℕ) (M ε : ℝ) : ℝ :=
  2*(4:ℝ)^n*((n:ℝ)^2+1)*Real.exp (-8*n) +
    (((K:ℝ)*(4*M/n)+(M^2*M/n))/ε^2)

theorem genuine_expected_lower_quantitative (K : ℕ) (hK : 1 ≤ K) {M h A : ℝ}
    (hM : 0 ≤ M) (hh0 : 0 ≤ h) (hh : h < 1) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (hn : 0 < n) (hMn : M ≤ n) (D : Decision n)
      (hD : ∀ e, Measurable (D e)) (ε : ℝ) (hε : 0 < ε),
      continuousValue K h M A ≤ (∫ u,genuineCostCore K M h A D u ∂genuineMarkedArrival (CompleteEdge n)) +
        C*(ε+(cutTolerance n+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)) +
        continuousValue K h M A * genuineBadBound K n M ε := by
  obtain ⟨C,hC,hLower⟩ := deterministic_value_pathwise_lower K hK hM hh0 hh hA
  refine ⟨C,hC,?_⟩
  intro n hn hMn D hD ε hε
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

  have htol : 0 ≤ cutTolerance n := by unfold cutTolerance; positivity
  let Error := C*(ε+(cutTolerance n+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2))
  have hError : 0 ≤ Error := by
    unfold Error
    exact mul_nonneg hC (add_nonneg hε.le (div_nonneg (add_nonneg htol (by positivity))
      (mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg _))))
  have hGood (u : OfferSample (CompleteEdge n)) (hu : u ∉ Bad) :
      continuousValue K h M A-Error ≤ genuineCostCore K M h A D u := by
    have hcut (t : ℝ) (ht : t ∈ Set.Icc 0 h) (U V : Finset (Fin n)) :
        |unseenCount t (cutEdges U V) u - (1-t)*(cutEdges U V).card| ≤ cutTolerance n :=
      (lt_of_not_ge (fun h => hu (Or.inl ⟨t,⟨ht.1,ht.2.trans hh.le⟩,U,V,h⟩))).le
    have hnoise (t : ℝ) (ht : t ∈ Set.Icc 0 h) (k : Fin K) :
        ‖stateNoise K M D k t u‖ ≤ ε :=
      le_of_not_gt (fun h => hu (Or.inr (Or.inl (mem_iUnion.mpr ⟨k,t,ht,h⟩))))
    have hpaid : ‖genuinePaidNoise K M D h u‖ ≤ ε :=
      le_of_not_gt (fun hf => hu (Or.inr (Or.inr ⟨h,⟨hh0,le_rfl⟩,hf⟩)))
    have hL := hLower hn hMn D hD u htol hε.le hcut hnoise hpaid
    change continuousValue K h M A ≤ genuineCostCore K M h A D u+Error at hL
    exact sub_le_iff_le_add.mpr hL
  have hB : 0 ≤ genuineBadBound K n M ε := by unfold genuineBadBound; positivity
  have hJ : 0 ≤ continuousValue K h M A := by
    obtain ⟨hNe,hBb⟩ := continuousCosts_valid K hh0 hM hA
    exact le_csInf hNe (fun _ hx => by
      obtain ⟨c,z,hc,hz,rfl⟩ := hx
      unfold actualCost terminal running
      exact add_nonneg (intervalIntegral.integral_nonneg hh0 (fun t ht =>
        add_nonneg (sum_nonneg (fun i _ => sum_nonneg (fun j _ => div_nonneg
          (mul_nonneg (pairRate_nonneg (hz.feasible_path t ht) i j) (sq_nonneg _)) (by norm_num))))
          (sum_nonneg (fun i _ => div_nonneg (mul_nonneg
            (giantRate_nonneg (hz.feasible_path t ht) i) (sq_nonneg _)) (by norm_num)))))
        (mul_nonneg hA (sum_nonneg (fun i _ => (hz.feasible_path h ⟨hh0,le_rfl⟩).1 i))))
  change continuousValue K h M A ≤ (∫ u,genuineCostCore K M h A D u ∂μ) + Error +
     continuousValue K h M A * genuineBadBound K n M ε
  rcases actual_expected_value_from_bad_events K hM hA hn D hD Bad _ Error hBad hGood with hL | hL
  · nlinarith only [hL,mul_nonneg hError hB]
  · have Hi : 0 ≤ ∫ u,genuineCostCore K M h A D u ∂μ :=
      integral_nonneg (fun u => genuineCostCore_nonnegative K M h hA D u hn)
    nlinarith only [hL,Hi,mul_nonneg hJ hB]

#print axioms genuine_expected_lower_quantitative
