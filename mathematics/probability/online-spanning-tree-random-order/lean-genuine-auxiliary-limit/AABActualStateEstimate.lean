import AABVirtualPathScore

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 2000

variable {n K : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

section
attribute [local irreducible] priorOffers virtualMerge actualVirtualReplay virtualState

theorem virtualCoordinateScore_measurable (K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (k : Fin K) (e : CompleteEdge n) :
    Measurable (virtualCoordinateScore K M D k e) := by
  let Z := ℝ × (OfferSample (CompleteEdge n) × ℝ)
  let b (z : Z) := actualVirtualReplay K M D z.1 z.2.1
  have ha : Measurable (fun z : Z => z.1) := measurable_fst
  have hu : Measurable (fun z : Z => z.2.1) := measurable_fst.comp measurable_snd
  have hpair := ha.prodMk hu
  have hb : Measurable b := (actualVirtualReplay_measurable K M D hD).comp hpair
  have hp : Measurable (fun z : Z => priorOffers z.1 z.2.1) :=
    priorOffers_joint_measurable.comp hpair
  have hw : Measurable (fun z : Z => z.2.2) := measurable_snd.comp measurable_snd
  have hd : Measurable (fun z : Z => D e (z.1,priorOffers z.1 z.2.1,b z,z.2.2)) :=
    (hD e).comp (ha.prodMk (hp.prodMk (hb.prodMk hw)))
  have hs : MeasurableSet {z : Z | z.2.2 ≤ M/n ∧ D e (z.1,priorOffers z.1 z.2.1,b z,z.2.2) = true} :=
    (measurableSet_le hw measurable_const).inter ((measurableSet_singleton true).preimage hd)
  have hm : Measurable (fun q : VirtualPartition n => virtualMerge q K (q e.val.1) (q e.val.2)) :=
    measurable_of_finite _
  classical
  have hEq : (fun z : Z => virtualAccept K M D z.2.1 (b z) e z.1 z.2.2) =
      Set.piecewise {z : Z | z.2.2 ≤ M/n ∧ D e (z.1,priorOffers z.1 z.2.1,b z,z.2.2) = true}
        (fun z => virtualMerge (b z) K (b z e.val.1) (b z e.val.2)) b := by
    funext z
    by_cases h : z.2.2 ≤ M/n ∧ D e (z.1,priorOffers z.1 z.2.1,b z,z.2.2) = true
    · simp [virtualAccept,Set.piecewise,h]
    · simp [virtualAccept,Set.piecewise,h]
  have hf : Measurable (fun z : Z => virtualAccept K M D z.2.1 (b z) e z.1 z.2.2) := by
    rw [hEq]
    exact (hm.comp hb).piecewise hs hb
  have hv : Measurable (fun q : VirtualPartition n => virtualState q K k) := measurable_of_finite _
  have hout := (hv.comp hf).sub (hv.comp hb)
  unfold virtualCoordinateScore
  exact hout
end

theorem actualVirtualReplay_valid (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (D : Decision n)
    (a : ℝ) (u : OfferSample (CompleteEdge n)) :
    validVirtual (actualVirtualReplay K M D a u) K := by
  have h (L : List (CompleteEdge n)) (b : VirtualPartition n) (hb : validVirtual b K) :
      validVirtual (L.foldl (virtualOfferStep K M D a u) b) K := by
    induction L generalizing b with
    | nil => exact hb
    | cons e L ih =>
      rw [List.foldl_cons]
      apply ih
      unfold virtualOfferStep
      split
      · exact validVirtual_merge b K _ _ hb (actualMergeLabels_positive b _) (actualMergeLabels_positive b _)
      · exact hb
  exact h _ _ (validVirtual_initial n K hK)

theorem virtualCoordinateScore_bounds (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (D : Decision n) (k : Fin K)
    (hn : 0 < n) :
    (∀ e z, ‖virtualCoordinateScore K M D k e z‖ ≤ 2/n) ∧
    (∀ e a u w, M/n < w → virtualCoordinateScore K M D k e (a,u,w) = 0) := by
  constructor
  · rintro e ⟨a,u,w⟩
    let b := actualVirtualReplay K M D a u
    change ‖virtualState (virtualAccept K M D u b e a w) K k - virtualState b K k‖ ≤ 2/n
    unfold virtualAccept
    split
    · exact active_virtual_merge_diff_bound _ hn (actualVirtualReplay_valid K hK M D a u) _ _ k
    · simpa using (div_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n))
  · intro e a u w hw
    simp [virtualCoordinateScore,virtualAccept,not_le_of_gt hw]

theorem marked_clock_support (E : Type*) [Fintype E] :
    ∀ᵐ u ∂genuineMarkedArrival E, ∀ e : E, (u e).1 ∈ Set.Ioc (0:ℝ) 1 := by
  let m := genuineMarkedArrival E
  apply Filter.eventually_all.mpr
  intro e
  have hm : m.map (fun u : OfferSample E => (u e).1) = unitUniform :=
    ((measurePreserving_fst (μ:=unitUniform) (ν:=unitUniform)).comp
      (measurePreserving_eval (fun _ : E => offerLaw) e)).map_eq
  have he : (fun u : OfferSample E => (u e).1) ⁻¹' (Set.Ioc (0:ℝ) 1)ᶜ = {u | (u e).1 ∉ Set.Ioc (0:ℝ) 1} := rfl
  have hz : unitUniform (Set.Ioc (0:ℝ) 1)ᶜ = 0 := by
    rw [unitUniform,Measure.restrict_apply measurableSet_Ioc.compl]
    have hh : (Set.Ioc (0:ℝ) 1)ᶜ ∩ Set.Icc 0 1 = {0} := by
      ext x
      simp only [mem_inter_iff,mem_compl_iff,Set.mem_Ioc,Set.mem_Icc,mem_singleton_iff]
      constructor
      · rintro ⟨hh,h0,h1⟩
        exact le_antisymm (le_of_not_gt (fun h => hh ⟨h,h1⟩)) h0
      · rintro rfl; norm_num
    rw [hh,measure_singleton]
  rw [← hm] at hz
  have hp : Measurable (fun u : OfferSample E => (u e).1) := measurable_fst.comp (measurable_pi_apply e)
  rw [Measure.map_apply hp measurableSet_Ioc.compl,he] at hz
  exact ae_iff.mpr hz

def stateNoise (K : ℕ) (M : ℝ) (D : Decision n) (k : Fin K) (h : ℝ)
    (u : OfferSample (CompleteEdge n)) : ℝ :=
    virtualState (inclusiveVirtualReplay K M D h u) K k - virtualState (initialPartition n) K k -
      ∫ a,replayRate (virtualCoordinateScore K M D k) u a ∂windowVolume h

theorem actual_virtual_state_noise_uniform (K : ℕ) (hK : 1 ≤ K) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h < 1) (hn : 0 < n) (M : ℝ) (hM : 0 ≤ M) (hMn : M ≤ n)
    (D : Decision n) (hD : ∀ e, Measurable (D e)) (k : Fin K) (ε : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal (ε^2) * genuineMarkedArrival (CompleteEdge n)
      {u | ∃ a ∈ Set.Icc 0 h, ε < ‖stateNoise K M D k a u‖} ≤ ENNReal.ofReal (4*M/n) := by
  let F := virtualCoordinateScore K M D k
  let m := genuineMarkedArrival (CompleteEdge n)
  have hN := actual_replay_MST_uniform_probability h h0 h1 n hn (completeEdge_card_le n)
    F (virtualCoordinateScore_measurable K M D hD k) 2 M (by norm_num) hM hMn
    (virtualCoordinateScore_bounds K hK M D k hn).1 (virtualCoordinateScore_bounds K hK M D k hn).2 ε hε
  have he : {u | ∃ a ∈ Set.Icc 0 h, ε < ‖stateNoise K M D k a u‖} =ᵐ[m]
      {u | ∃ a ∈ Set.Icc 0 h, ε < ‖replayTerminalError a F u‖} := by
    filter_upwards [marked_clock_support (CompleteEdge n),actual_marked_times_distinct (E:=CompleteEdge n)] with u hu hu'
    change (∃ a ∈ Set.Icc 0 h, ε < ‖stateNoise K M D k a u‖) =
      (∃ a ∈ Set.Icc 0 h, ε < ‖replayTerminalError a F u‖)
    have hs (a : ℝ) : stateNoise K M D k a u = replayTerminalError a F u := by
      unfold stateNoise replayTerminalError F
      rw [sorted_replay_path_telescope K M D k a u hu' (fun e => (hu e).1) (fun e => (hu e).2)]
    simp_rw [hs]
  rw [measure_congr he]
  norm_num at hN
  exact hN

#print axioms actual_virtual_state_noise_uniform
end AABFluid
