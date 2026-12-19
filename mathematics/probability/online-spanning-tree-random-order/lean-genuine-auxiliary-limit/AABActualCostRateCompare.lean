import AABActualPathComparison
import AABValue

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

local instance {m : ℕ} : MeasurableSpace (Option (Fin m)) := ⊤
local instance {m : ℕ} : MeasurableSingletonClass (Option (Fin m)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem running_eq_activeTypes {K : ℕ} (z : State K) (c : Rates K) :
    running z c = ∑ i : ActiveType K, classIdealRate z i * (c i)^2/2 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

theorem actual_price_rate_ge_running (K : ℕ) (hK : 1 ≤ K) {M h Δ : ℝ}
    (hM : 0 ≤ M) (hMn : M ≤ n) (hh : h < 1) (hn : 0 < n)
    (D : Decision n) (hD : ∀ e, Measurable (D e)) (u : OfferSample (CompleteEdge n))
    (a : ℝ) (ha : a ∈ Set.Icc 0 h)
    (hcut : ∀ U V : Finset (Fin n),
       |unseenCount a (cutEdges U V) u - (1-a)*(cutEdges U V).card| ≤ Δ) :
    running (virtualState (actualVirtualReplay K M D a u) K) (genuineAdaptiveControl K M D u a) ≤
      replayRateStrict (genuinePaidScore K M D) u a +
        (Fintype.card (ActiveType K):ℝ) * (M^2/2*((Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2))) := by
  let b := actualVirtualReplay K M D a u
  let c := genuineAdaptiveControl K M D u a
  let E := (Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)
  have hE : 0 ≤ E := by
    have hΔ : 0 ≤ Δ := (abs_nonneg _).trans (hcut ∅ ∅)
    exact div_nonneg (add_nonneg hΔ (by positivity))
      (mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg _))
  have hc (i : ActiveType K) : c i ∈ Set.Icc 0 M :=
    classControl_mem_Icc K M D hD _ u a hn hM hMn
  rw [running_eq_activeTypes]
  calc
    _ ≤ ∑ i : ActiveType K, (normalizedUnseen n a (classEdges b K i) u * (c i)^2/2 + M^2/2*E) := by
      apply Finset.sum_le_sum
      intro i _
      let r := normalizedUnseen n a (classEdges b K i) u
      let s := classIdealRate (virtualState b K) i
      have hs : s-r ≤ E := by
        have he := classEdges_normalized_error b hn u ha hh hcut i
        have hh : -(r-s) ≤ E := (neg_le_abs (r-s)).trans he
        linarith only [hh]
      have hm := mul_nonneg (sub_nonneg.mpr (hc i).2) (add_nonneg hM (hc i).1)
      have hpow : (c i)^2 ≤ M^2 := by nlinarith only [hm]
      change s*(c i)^2/2 ≤ r*(c i)^2/2+M^2/2*E
      have htot := mul_le_mul hs hpow (sq_nonneg (c i)) hE
      nlinarith only [htot]
    _ = (∑ i : ActiveType K, normalizedUnseen n a (classEdges b K i) u * (c i)^2/2) +
        (Fintype.card (ActiveType K):ℝ)*(M^2/2*E) := by simp [Finset.sum_add_distrib,nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (genuine_adaptive_price_lower K hK M D hD u a (ha.2.trans_lt hh) hn) _

#print axioms actual_price_rate_ge_running

theorem deterministic_value_pathwise_lower (K : ℕ) (hK : 1 ≤ K)
    {M h A : ℝ} (hM : 0 ≤ M) (hh0 : 0 ≤ h) (hh : h < 1) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (hn : 0 < n) (hMn : M ≤ n) (D : Decision n)
      (hD : ∀ e, Measurable (D e)) (u : OfferSample (CompleteEdge n)) {Δ ε : ℝ}
      (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε)
      (hcut : ∀ t ∈ Set.Icc 0 h, ∀ U V : Finset (Fin n),
        |unseenCount t (cutEdges U V) u - (1-t)*(cutEdges U V).card| ≤ Δ)
      (hnoise : ∀ t ∈ Set.Icc 0 h, ∀ k : Fin K, ‖stateNoise K M D k t u‖ ≤ ε)
      (hpaid : ‖genuinePaidNoise K M D h u‖ ≤ ε),
      continuousValue K h M A ≤
        genuinePaidTotal K M D h u + terminal A (actualStatePath K M D u h) +
        C * (ε + (Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)) := by
  obtain ⟨C0,hC0,hRobust⟩ := robust_same_control_feasible_ode (K:=K) hh0 hM
  obtain ⟨_,Lc,_,Bc,_,hLc,_,hBc⟩ := uniform_control_model K M
  let N := (Fintype.card (ActiveType K):ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let S := h*N*(2*M)
  let Q := h*N*(M^2/2)
  let C1 := (h*Lc+A*K)*C0
  have hS : 0 ≤ S := by unfold S; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hC1 : 0 ≤ C1 := by unfold C1; positivity
  refine ⟨1+Q+C1*(1+S),by positivity,?_⟩
  intro n hn hMn D hD u Δ ε hΔ hε hcut hnoise hpaid
  let E := (Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)
  have hE : 0 ≤ E := div_nonneg (add_nonneg hΔ (by positivity))
    (mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg _))
  let v := actualStatePath K M D u
  let c := genuineAdaptiveControl K M D u
  have hv : Measurable v := actualStatePath_measurable K M D u
  have hf (t : ℝ) (_ : t ∈ Set.Icc 0 h) : feasible (v t) :=
    virtualState_feasible K _ hn
  have hc := genuineAdaptiveControl_isControl K M D hD u hn hM hMn
  have hres (t : ℝ) (ht : t ∈ Set.Icc 0 h) :
      ‖v t-(initial K + ∫ s in 0..t,dynamics (v s) (c s))‖ ≤ ε+S*E := by
    have H := actual_state_path_residual K hK hM hMn hh hn D hD u hε hΔ hnoise hcut t ht
    convert H using 1
    dsimp [S,N,E]
    ring
  obtain ⟨z,hz,hclose⟩ := hRobust c hc v hv hf (ε+S*E) (by positivity) hres
  let L := (Lc:ℝ)*C0*(ε+S*E)
  let F := genuinePaidScore K M D
  let f (t : ℝ) := replayRateStrict F u t
  have hfInt : IntervalIntegrable f volume 0 h :=
    strictRate_interval_integrable F (genuinePaidScore_measurable K M D hD) u _
      (div_nonneg hM (Nat.cast_nonneg n)) (genuinePaidScore_bounds K M D hM).1 ⟨hh0,le_rfl⟩ hh
  let g (t : ℝ) := running (z t) (c t)
  have hgInt : IntervalIntegrable g volume 0 h :=
    bounded_interval_integrable_vector
      ((joint_running_smooth K).continuous.measurable.comp
        (hz.continuous_path.measurable.prodMk hc.1)).stronglyMeasurable hh0
      (fun t ht => by simpa [Real.norm_eq_abs] using hBc (z t,c t) ⟨hz.feasible_path t ht,hc.2 t⟩)
  have hle : (∫ t in 0..h,g t) ≤ ∫ t in 0..h,f t + N*(M^2/2*E)+L := by
    apply intervalIntegral.integral_mono_ae_restrict hh0 hgInt ((hfInt.add intervalIntegrable_const).add intervalIntegrable_const)
    filter_upwards [actualVirtualReplay_eq_inclusive_ae K M D u (volume.restrict (Set.Icc 0 h)),
      ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht hwin
    have htc := hclose t hwin
    have hnrm := hLc.norm_sub_le (x:=(z t,c t)) (y:=(v t,c t))
      ⟨hz.feasible_path t hwin,hc.2 t⟩ ⟨hf t hwin,hc.2 t⟩
    simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at hnrm
    have hDiff : running (z t) (c t)-running (v t) (c t) ≤ L := by
      rw [Real.norm_eq_abs] at hnrm
      calc
        _ ≤ |running (z t) (c t)-running (v t) (c t)| := le_abs_self _
        _ ≤ (Lc:ℝ)*‖z t-v t‖ := hnrm
        _ ≤ (Lc:ℝ)*(C0*(ε+S*E)) := mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev (z t) (v t)] using htc) Lc.coe_nonneg
        _ = L := by dsimp [L]; ring
    have hlow := actual_price_rate_ge_running K hK hM hMn hh hn D hD u t hwin (hcut t hwin)
    rw [ht] at hlow
    change running (v t) (c t) ≤ f t+N*(M^2/2*E) at hlow
    change running (z t) (c t) ≤ f t+N*(M^2/2*E)+L
    linarith only [hDiff,hlow]
  rw [intervalIntegral.integral_add (hfInt.add intervalIntegrable_const) intervalIntegrable_const,
    intervalIntegral.integral_add hfInt intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_const,sub_zero] at hle
  have hpaid' : (∫ t in 0..h,f t) ≤ genuinePaidTotal K M D h u+ε := by
    rw [intervalIntegral.integral_of_le hh0]
    have hP := (neg_le_abs (genuinePaidNoise K M D h u)).trans (by
      simpa only [Real.norm_eq_abs] using hpaid)
    unfold genuinePaidNoise at hP
    change -(genuinePaidTotal K M D h u-(∫ t in Set.Ioc 0 h,f t)) ≤ ε at hP
    linarith only [hP]
  have hTerm := terminal_cost_bound hA (z h) (v h)
    (show ‖z h-v h‖ ≤ C0*(ε+S*E) by rw [norm_sub_rev]; exact hclose h ⟨hh0,le_rfl⟩)
  have hTerm' := (le_abs_self _).trans hTerm
  have hb := (continuousCosts_valid K hh0 hM hA).2
  refine (csInf_le hb (show actualCost h A c z ∈ continuousCosts K h M A from ⟨c,z,hc,hz,rfl⟩)).trans ?_
  unfold actualCost
  change (∫ t in 0..h,g t) + terminal A (z h) ≤ _
  have main : (∫ t in 0..h,g t) + terminal A (z h) ≤
      genuinePaidTotal K M D h u + terminal A (v h) + (ε+Q*E+C1*(ε+S*E)) := by
    dsimp [Q,C1,L] at *
    try simp only [smul_eq_mul] at hle
    nlinarith only [hle,hpaid',hTerm']
  refine main.trans ?_
  change _ ≤ genuinePaidTotal K M D h u+terminal A (v h)+(1+Q+C1*(1+S))*(ε+E)
  nlinarith only [mul_nonneg hQ hε,mul_nonneg (mul_nonneg hC1 hS) hε,
    mul_nonneg hC1 hE,hE]

#print axioms deterministic_value_pathwise_lower
