import AABActualThresholdDecision
import AABActualTerminalPenalty

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem state_residual_from_actual_rate (K : ℕ) (hK : 1 ≤ K) {M h ε R : ℝ}
    (hM : 0 ≤ M) (hh : h < 1) (hn : 0 < n)
    (D : Decision n) (hD : ∀ e, Measurable (D e)) (u : OfferSample (CompleteEdge n))
    (hε : 0 ≤ ε) (hR : 0 ≤ R) (c : ℝ → Rates K) (hc : isControl M c)
    (hnoise : ∀ a ∈ Set.Icc 0 h, ∀ k : Fin K, ‖stateNoise K M D k a u‖ ≤ ε)
    (hbound : ∀ t ∈ Set.Icc 0 h, ∀ k : Fin K,
      ‖replayRateStrict (virtualCoordinateScore K M D k) u t -
      dynamics (virtualState (actualVirtualReplay K M D t u) K) (c t) k‖ ≤ R)
    (a : ℝ) (ha : a ∈ Set.Icc 0 h) :
    ‖actualStatePath K M D u a -
      (initial K + ∫ t in 0..a, dynamics (actualStatePath K M D u t) (c t))‖ ≤ ε+h*R := by
  let v := actualStatePath K M D u
  have hh0 : 0 ≤ h := ha.1.trans ha.2
  obtain ⟨_,_,B,_,_,_,hB,_⟩ := uniform_control_model K M
  have hi : IntervalIntegrable (fun t => dynamics (v t) (c t)) volume 0 a :=
    bounded_interval_integrable_vector
      ((joint_dynamics_smooth K).continuous.measurable.comp
        ((actualStatePath_measurable K M D u).prodMk hc.1)).stronglyMeasurable ha.1
      (fun t ht => hB (v t,c t) ⟨virtualState_feasible K _ hn,hc.2 t⟩)
  have hbase : ‖v a - (initial K + ∫ t in 0..a, dynamics (v t) (c t))‖ ≤ ε+h*R := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    let F := virtualCoordinateScore K M D k
    let A (t : ℝ) := replayRateStrict F u t
    let G (t : ℝ) := dynamics (v t) (c t) k
    let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin K => ℝ) k
    have hIntG : IntervalIntegrable G volume 0 a :=
      bounded_interval_integrable_vector
        ((continuous_apply k).measurable.comp ((joint_dynamics_smooth K).continuous.measurable.comp
          ((actualStatePath_measurable K M D u).prodMk hc.1))).stronglyMeasurable ha.1
        (fun t ht => (norm_le_pi_norm (dynamics (v t) (c t)) k).trans
          (hB (v t,c t) ⟨virtualState_feasible K _ hn,hc.2 t⟩))
    have hF := virtualCoordinateScore_bounds K hK M D k hn
    have hIntA : IntervalIntegrable A volume 0 a :=
      strictRate_interval_integrable F (virtualCoordinateScore_measurable K M D hD k) u _
        (div_nonneg (by norm_num) (Nat.cast_nonneg n)) hF.1 ha hh
    have hErr (t : ℝ) (ht : t ∈ Set.Icc 0 h)
        (hv : actualVirtualReplay K M D t u = inclusiveVirtualReplay K M D t u) :
        ‖A t - G t‖ ≤ R := by
      have he := hbound t ht k
      rw [hv] at he
      exact he
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a:=0) (b:=a) (f:=fun t => A t-G t) (C:=R) (by
        filter_upwards [actualVirtualReplay_eq_inclusive_ae K M D u volume] with t ht
        intro hta
        rw [Set.uIoc_of_le ha.1] at hta
        exact hErr t ⟨hta.1.le,hta.2.trans ha.2⟩ ht)
    rw [intervalIntegral.integral_sub hIntA hIntG,sub_zero,abs_of_nonneg ha.1] at hI
    have hS := state_strict_integral_actual K M D u a k
    have hEq : v a k - initial K k - (∫ t in 0..a,A t) = stateNoise K M D k a u := by
      rw [intervalIntegral.integral_of_le ha.1,← virtualState_initial_exact K hn]
      exact hS
    have hP := L.intervalIntegral_comp_comm hi
    change (∫ t in 0..a,G t) = (∫ t in 0..a,dynamics (v t) (c t)) k at hP
    change ‖v a k - (initial K k + (∫ t in 0..a,dynamics (v t) (c t)) k)‖ ≤ _
    rw [← hP]
    have hAl : v a k - (initial K k + ∫ t in 0..a,G t) =
        stateNoise K M D k a u + ((∫ t in 0..a,A t) - ∫ t in 0..a,G t) := by
      rw [← hEq]
      abel
    rw [hAl]
    exact (norm_add_le _ _).trans
      (add_le_add (hnoise a ha k) (hI.trans (by simpa only [mul_comm R h] using mul_le_mul_of_nonneg_left ha.2 hR)))
  exact hbase


#print axioms state_residual_from_actual_rate

theorem deterministic_threshold_pathwise_upper (K : ℕ) (hK : 1 ≤ K)
    {M h A : ℝ} (hM : 0 ≤ M) (hh0 : 0 ≤ h) (hh : h < 1) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (hn : 0 < n) (hMn : M ≤ n) (c : ℝ → Rates K)
      (hc : isControl M c) (z : ℝ → State K) (hz : Solution h c z)
      (u : OfferSample (CompleteEdge n)) {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε)
      (hcut : ∀ t ∈ Set.Icc 0 h, ∀ U V : Finset (Fin n),
        |unseenCount t (cutEdges U V) u - (1-t)*(cutEdges U V).card| ≤ Δ)
      (hnoise : ∀ t ∈ Set.Icc 0 h, ∀ k : Fin K,
        ‖stateNoise K M (deterministicThresholdDecision K c) k t u‖ ≤ ε)
      (hpaid : ‖genuinePaidNoise K M (deterministicThresholdDecision K c) h u‖ ≤ ε),
      genuineCostCore K M h A (deterministicThresholdDecision K c) u ≤ actualCost h A c z +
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
  intro n hn hMn c hc z hz u Δ ε hΔ hε hcut hnoise hpaid
  let D : Decision n := deterministicThresholdDecision K c
  have hD := deterministicThresholdDecision_measurable (n:=n) c hc.1
  let E := (Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)
  have hE : 0 ≤ E := div_nonneg (add_nonneg hΔ (by positivity))
    (mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg _))
  let v := actualStatePath K M D u
  have hv : Measurable v := actualStatePath_measurable K M D u
  have hf (t : ℝ) (_ : t ∈ Set.Icc 0 h) : feasible (v t) :=
    virtualState_feasible K _ hn
  have hres (t : ℝ) (ht : t ∈ Set.Icc 0 h) :
      ‖v t-(initial K + ∫ s in 0..t,dynamics (v s) (c s))‖ ≤ ε+S*E := by
    have H := state_residual_from_actual_rate K hK hM hh hn D hD u hε
      (R:=N*(2*M*E)) (by positivity) c hc hnoise
      (fun t ht k => thresholdActualDrift_error K hK c hc u hn hM hMn k ht hh (hcut t ht)) t ht
    convert H using 1
    dsimp [S]
    ring
  obtain ⟨z',hz',hclose'⟩ := hRobust c hc v hv hf (ε+S*E) (by positivity) hres
  have hEq := actual_control_solution_unique hh0 hc hz' hz
  have hclose (t : ℝ) (ht : t ∈ Set.Icc 0 h) :
      ‖v t - z t‖ ≤ C0*(ε+S*E) := by rw [← hEq ht]; exact hclose' t ht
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
  have hle : (∫ t in 0..h,f t) ≤ ∫ t in 0..h,g t+N*(M^2/2*E)+L := by
    apply intervalIntegral.integral_mono_ae_restrict hh0 hfInt ((hgInt.add intervalIntegrable_const).add intervalIntegrable_const)
    filter_upwards [actualVirtualReplay_eq_inclusive_ae K M D u (volume.restrict (Set.Icc 0 h)),
      ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht hwin
    have htc := hclose t hwin
    have hnrm := hLc.norm_sub_le (x:=(v t,c t)) (y:=(z t,c t))
      ⟨hf t hwin,hc.2 t⟩ ⟨hz.feasible_path t hwin,hc.2 t⟩
    simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at hnrm
    have hDiff : running (v t) (c t)-running (z t) (c t) ≤ L := by
      rw [Real.norm_eq_abs] at hnrm
      calc
        _ ≤ |running (v t) (c t)-running (z t) (c t)| := le_abs_self _
        _ ≤ (Lc:ℝ)*‖v t-z t‖ := hnrm
        _ ≤ (Lc:ℝ)*(C0*(ε+S*E)) := mul_le_mul_of_nonneg_left htc Lc.coe_nonneg
        _ = L := by dsimp [L]; ring
    have hlow := thresholdActualPrice_error K hK c hc u hn hM hMn hwin hh (hcut t hwin)
    change |f t-running (virtualState (actualVirtualReplay K M D t u) K) (c t)| ≤ N*(M^2/2*E) at hlow
    rw [ht] at hlow
    have hh' := (le_abs_self _).trans hlow
    change f t-running (v t) (c t) ≤ _ at hh'
    change f t ≤ running (z t) (c t)+N*(M^2/2*E)+L
    linarith only [hDiff,hh']
  rw [intervalIntegral.integral_add (hgInt.add intervalIntegrable_const) intervalIntegrable_const,
    intervalIntegral.integral_add hgInt intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_const,sub_zero] at hle
  have hpaid' : genuinePaidTotal K M D h u ≤ (∫ t in 0..h,f t)+ε := by
    rw [intervalIntegral.integral_of_le hh0]
    have hP := (le_abs_self (genuinePaidNoise K M D h u)).trans (by
      simpa only [Real.norm_eq_abs] using hpaid)
    unfold genuinePaidNoise at hP
    change genuinePaidTotal K M D h u-(∫ t in Set.Ioc 0 h,f t) ≤ ε at hP
    linarith only [hP]
  have hTerm := terminal_cost_bound hA (v h) (z h) (hclose h ⟨hh0,le_rfl⟩)
  have hTerm' := (le_abs_self _).trans hTerm
  unfold genuineCostCore actualCost
  change genuinePaidTotal K M D h u + terminal A (v h) ≤ (∫ t in 0..h,g t) + terminal A (z h) + _
  have main : genuinePaidTotal K M D h u + terminal A (v h) ≤
      (∫ t in 0..h,g t) + terminal A (z h) + (ε+Q*E+C1*(ε+S*E)) := by
    dsimp [Q,C1,L] at *
    try simp only [smul_eq_mul] at hle
    nlinarith only [hle,hpaid',hTerm']
  refine main.trans ?_
  change _ ≤ (∫ t in 0..h,g t) + terminal A (z h) +(1+Q+C1*(1+S))*(ε+E)
  nlinarith only [mul_nonneg hQ hε,mul_nonneg (mul_nonneg hC1 hS) hε,
    mul_nonneg hC1 hE,hE]

#print axioms deterministic_threshold_pathwise_upper
