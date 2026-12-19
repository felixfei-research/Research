import AABActualPriceDrift

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1500000
variable {n : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local irreducible] actualVirtualReplay virtualMerge priorOffers

theorem genuinePaidScore_measurable (K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (e : CompleteEdge n) :
    Measurable (genuinePaidScore K M D e) := by
  classical
  let Z := ℝ × (OfferSample (CompleteEdge n) × ℝ)
  let b (z : Z) := actualVirtualReplay K M D z.1 z.2.1
  have ht : Measurable (fun z : Z => z.1) := measurable_fst
  have hu : Measurable (fun z : Z => z.2.1) := measurable_fst.comp measurable_snd
  have hw : Measurable (fun z : Z => z.2.2) := measurable_snd.comp measurable_snd
  have hb : Measurable b := (actualVirtualReplay_measurable K M D hD).comp (ht.prodMk hu)
  have hp := priorOffers_joint_measurable.comp (ht.prodMk hu)
  have hd : Measurable (fun z : Z => D e (z.1,priorOffers z.1 z.2.1,b z,z.2.2)) :=
    (hD e).comp (ht.prodMk (hp.prodMk (hb.prodMk hw)))
  have hAccept : Measurable (fun z : Z => classAcceptedWeight K M D z.2.1 z.1 e z.2.2) :=
    (measurable_const : Measurable fun _ : Z => (1:ℝ)).piecewise
      ((measurableSet_le hw measurable_const).inter ((measurableSet_singleton true).preimage hd))
      measurable_const
  have hDiff : MeasurableSet {z : Z | b z e.val.1 ≠ b z e.val.2} :=
    hb ((Set.toFinite {v : VirtualPartition n | v e.val.1 ≠ v e.val.2}).measurableSet)
  unfold genuinePaidScore
  exact (hw.mul hAccept).piecewise (hDiff.inter (measurableSet_le measurable_const hw)) measurable_const

def genuinePaidTotal (K : ℕ) (M : ℝ) (D : Decision n) (a : ℝ)
    (u : OfferSample (CompleteEdge n)) : ℝ :=
  ∑ e : CompleteEdge n,replayJump a (genuinePaidScore K M D) u e

def genuinePaidNoise (K : ℕ) (M : ℝ) (D : Decision n) (a : ℝ)
    (u : OfferSample (CompleteEdge n)) : ℝ :=
  genuinePaidTotal K M D a u -
    ∫ t in Set.Ioc 0 a, replayRateStrict (genuinePaidScore K M D) u t

theorem genuine_paid_noise_uniform (K : ℕ) {M h : ℝ} (hM : 0 ≤ M) (hMn : M ≤ n)
    (hh0 : 0 ≤ h) (hh : h < 1) (hn : 0 < n) (D : Decision n) (hD : ∀ e, Measurable (D e))
    (ε : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal (ε^2) * genuineMarkedArrival (CompleteEdge n)
      {u | ∃ a ∈ Set.Icc 0 h, ε < ‖genuinePaidNoise K M D a u‖} ≤ ENNReal.ofReal (M^2*M/n) := by
  obtain ⟨hb,hcut⟩ := genuinePaidScore_bounds K M D hM
  have hN := actual_replay_MST_uniform_probability h hh0 hh n hn (completeEdge_card_le n)
    (genuinePaidScore K M D) (genuinePaidScore_measurable K M D hD) M M hM hM hMn hb hcut ε hε
  have hs (a : ℝ) (u : OfferSample (CompleteEdge n)) :
      genuinePaidNoise K M D a u = replayTerminalError a (genuinePaidScore K M D) u := by
    unfold genuinePaidNoise genuinePaidTotal replayTerminalError windowVolume
    rw [integral_congr_ae (replayRate_weak_ae (volume.restrict (Set.Ioc 0 a))
      (genuinePaidScore K M D) u)]
  simpa only [hs] using hN

#print axioms genuine_paid_noise_uniform
