import AABActualRobustODE
import AABGenuinePaidNoise

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

def actualStatePath (K : ℕ) (M : ℝ) (D : Decision n) (u : OfferSample (CompleteEdge n))
    (a : ℝ) : State K := virtualState (inclusiveVirtualReplay K M D a u) K

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem actualStatePath_measurable (K : ℕ) (M : ℝ) (D : Decision n) (u : OfferSample (CompleteEdge n)) :
    Measurable (actualStatePath K M D u) :=
  (measurable_of_finite (fun b : VirtualPartition n => virtualState b K)).comp
      (inclusiveVirtualReplay_time_measurable K M D u)

theorem strictRate_interval_integrable {E : Type*} [Fintype E]
    (F : Replay E) (hF : ∀ e, Measurable (F e)) (u : OfferSample E)
    (c : ℝ) (hc : 0 ≤ c) (hbound : ∀ e z, ‖F e z‖ ≤ c)
    {a h : ℝ} (ha : a ∈ Set.Icc 0 h) (hh : h < 1) :
    IntervalIntegrable (replayRateStrict F u) volume 0 a := by
  have hm := (replayRate_measurable F hF).comp
    ((measurable_const : Measurable fun _ : ℝ => u).prodMk measurable_id)
  have hw : IntervalIntegrable (replayRate F u) volume 0 a :=
    bounded_interval_integrable_vector hm.stronglyMeasurable ha.1
      (fun _ ht => replayRate_norm_le F c hc hbound (ht.2.trans ha.2) hh u)
  exact hw.congr_ae (replayRate_weak_ae (volume.restrict (Ι 0 a)) F u)

theorem actual_state_path_residual (K : ℕ) (hK : 1 ≤ K) {M h Δ ε : ℝ}
    (hM : 0 ≤ M) (hMn : M ≤ n) (hh : h < 1) (hn : 0 < n)
    (D : Decision n) (hD : ∀ e, Measurable (D e)) (u : OfferSample (CompleteEdge n))
    (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ)
    (hnoise : ∀ a ∈ Set.Icc 0 h, ∀ k : Fin K, ‖stateNoise K M D k a u‖ ≤ ε)
    (hcut : ∀ t ∈ Set.Icc 0 h, ∀ U V : Finset (Fin n),
       |unseenCount t (cutEdges U V) u - (1-t)*(cutEdges U V).card| ≤ Δ)
    (a : ℝ) (ha : a ∈ Set.Icc 0 h) :
    ‖actualStatePath K M D u a -
      (initial K + ∫ t in 0..a, dynamics (actualStatePath K M D u t) (genuineAdaptiveControl K M D u t))‖ ≤
    ε + h * (Fintype.card (ActiveType K):ℝ) * (2*M*((Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2))) := by
  let R := (Fintype.card (ActiveType K):ℝ) * (2*M*((Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)))
  let v := actualStatePath K M D u
  let c := genuineAdaptiveControl K M D u
  have hh0 : 0 ≤ h := ha.1.trans ha.2
  have hR : 0 ≤ R := by
    unfold R
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
      (div_nonneg (add_nonneg hΔ (by positivity))
        (mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg _))))
  have hc := genuineAdaptiveControl_isControl K M D hD u hn hM hMn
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
      have h := genuine_adaptive_drift_uniform_error K hK hM hMn D hD u hn k ht hh (hcut t ht)
      rw [idealAdaptiveDrift_eq_dynamics,hv] at h
      exact h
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
  convert hbase using 1 <;> unfold R <;> ring

#print axioms actual_state_path_residual
