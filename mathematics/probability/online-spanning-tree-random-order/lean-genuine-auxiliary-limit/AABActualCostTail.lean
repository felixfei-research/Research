import AABActualThresholdUpper

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1300000
variable {n : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem genuine_price_rate_bound (K : ℕ) {M h : ℝ} (hM : 0 ≤ M) (hMn : M ≤ n)
    (hn : 0 < n) (hh : h < 1) (D : Decision n) (hD : ∀ e, Measurable (D e))
    (u : OfferSample (CompleteEdge n)) (a : ℝ) (ha : a ≤ h) :
    replayRateStrict (genuinePaidScore K M D) u a ≤ M^2/(1-h) := by
  let F := genuinePaidScore K M D
  let p : ℝ := M/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ p := div_nonneg hM hn'.le
  have hp1 : p ≤ 1 := (div_le_one hn').mpr hMn
  obtain ⟨hb,hcut⟩ := genuinePaidScore_bounds K M D hM
  have hInt (e : CompleteEdge n) :
      (∫ w,F e (a,priorOffers a u,w) ∂unitUniform) ≤ p^2 := by
    have hm : Measurable (fun w : ℝ => F e (a,priorOffers a u,w)) := (genuinePaidScore_measurable K M D hD e).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hi : Integrable (fun w => F e (a,priorOffers a u,w)) unitUniform :=
      Integrable.of_bound hm.aestronglyMeasurable p (ae_of_all _ (fun w => hb e _))
    let g := (Set.Iic p).indicator (fun _ : ℝ => p)
    have hg : Integrable g unitUniform := (integrable_const p).indicator measurableSet_Iic
    have hfg (w : ℝ) : F e (a,priorOffers a u,w) ≤ g w := by
      by_cases hw : w ≤ p
      · rw [show g w = p from Set.indicator_of_mem (Set.mem_Iic.mpr hw) _]
        exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb e (a,priorOffers a u,w))
      · rw [show g w = 0 from Set.indicator_of_notMem (fun hm => hw (Set.mem_Iic.mp hm)) _]
        exact le_of_eq (hcut e a (priorOffers a u) w (lt_of_not_ge hw))
    refine (integral_mono hi hg hfg).trans_eq ?_
    simp only [g,integral_indicator measurableSet_Iic,integral_const,smul_eq_mul,
      Measure.real,Measure.restrict_apply_univ,unitUniform_price_mass hp hp1,ENNReal.toReal_ofReal hp]
    ring
  have hsum : (∑ e : CompleteEdge n, if a < (u e).1 then
      ∫ w,F e (a,priorOffers a u,w) ∂unitUniform else 0) ≤ M^2 := by
    calc
      _ ≤ ∑ _ : CompleteEdge n,p^2 := by
        apply Finset.sum_le_sum
        intro e _
        split
        · exact hInt e
        · positivity
      _ = (Fintype.card (CompleteEdge n):ℝ)*p^2 := by simp [nsmul_eq_mul]
      _ ≤ (n:ℝ)^2*p^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast completeEdge_card_le n) (sq_nonneg _)
      _ = _ := by unfold p; field_simp [hn'.ne']
  change (1-a)⁻¹ * (∑ e : CompleteEdge n, if a < (u e).1 then
      ∫ w,F e (a,priorOffers a u,w) ∂unitUniform else 0) ≤ _
  have hha : 0 < 1-a := sub_pos.mpr (ha.trans_lt hh)
  calc
    _ ≤ (1-a)⁻¹ * M^2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hha.le)
    _ ≤ (1-h)⁻¹ * M^2 :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (sub_pos.mpr hh) (sub_le_sub_left ha 1)) (sq_nonneg _)
    _ = _ := by rw [div_eq_mul_inv,mul_comm]

theorem genuineCostCore_global_upper (K : ℕ) {M h A : ℝ} (hM : 0 ≤ M) (hMn : M ≤ n)
    (hn : 0 < n) (hh0 : 0 ≤ h) (hh : h < 1) (hA : 0 ≤ A) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (u : OfferSample (CompleteEdge n)) :
    genuineCostCore K M h A D u ≤ h*(M^2/(1-h))+A+‖genuinePaidNoise K M D h u‖ := by
  let F := genuinePaidScore K M D
  have hi := strictRate_interval_integrable F (genuinePaidScore_measurable K M D hD) u
    (M/n) (div_nonneg hM (Nat.cast_nonneg n)) (genuinePaidScore_bounds K M D hM).1 ⟨hh0,le_rfl⟩ hh
  have h1 : (∫ t in 0..h, replayRateStrict F u t) ≤ h*(M^2/(1-h)) := by
    refine (intervalIntegral.integral_mono_on hh0 hi intervalIntegrable_const
      (fun t ht => genuine_price_rate_bound K hM hMn hn hh D hD u t ht.2)).trans_eq ?_
    simp [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_div_assoc]
  have hle := (le_abs_self (genuinePaidNoise K M D h u))
  unfold genuinePaidNoise at hle
  change genuinePaidTotal K M D h u - (∫ t in Set.Ioc 0 h,replayRateStrict F u t) ≤ _ at hle
  rw [← intervalIntegral.integral_of_le hh0] at hle
  have hb := virtualState_feasible K (inclusiveVirtualReplay K M D h u) hn
  have hT : terminal A (actualStatePath K M D u h) ≤ A := by
    unfold terminal actualStatePath
    refine mul_le_of_le_one_right hA ?_
    refine (sum_le_sum (s:=univ) (fun i _ => ?_)).trans hb.2
    change virtualState (inclusiveVirtualReplay K M D h u) K i ≤
      ((i.val+1:ℕ):ℝ)*virtualState (inclusiveVirtualReplay K M D h u) K i
    exact le_mul_of_one_le_left (hb.1 i) (by exact_mod_cast Nat.succ_pos i.val)
  unfold genuineCostCore
  rw [Real.norm_eq_abs]
  change _ ≤ _ + |genuinePaidTotal K M D h u - ∫ t in Set.Ioc 0 h,replayRateStrict F u t|
  rw [← intervalIntegral.integral_of_le hh0]
  linarith only [h1,hle,hT]

theorem genuinePaidNoise_L2 (K : ℕ) {M h : ℝ} (hM : 0 ≤ M) (hMn : M ≤ n)
    (hn : 0 < n) (hh0 : 0 ≤ h) (hh : h < 1) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) :
    (∫ u,(genuinePaidNoise K M D h u)^2 ∂genuineMarkedArrival (CompleteEdge n)) ≤ M^2*M/n := by
  have hL := actual_replay_MST_Terminal_L2 h hh0 hh n hn (completeEdge_card_le n)
    (genuinePaidScore K M D) (genuinePaidScore_measurable K M D hD) M M hM hM hMn
    (genuinePaidScore_bounds K M D hM).1 (genuinePaidScore_bounds K M D hM).2
  have he (u : OfferSample (CompleteEdge n)) :
      genuinePaidNoise K M D h u = replayTerminalError h (genuinePaidScore K M D) u := by
    unfold genuinePaidNoise genuinePaidTotal replayTerminalError windowVolume
    rw [integral_congr_ae (replayRate_weak_ae (volume.restrict (Set.Ioc 0 h))
      (genuinePaidScore K M D) u)]
  simpa only [he] using hL

#print axioms genuineCostCore_global_upper
#print axioms genuinePaidNoise_L2
