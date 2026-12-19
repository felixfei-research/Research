import AABRepairEarlyTail
import AABRepairEarlyResidual
import AABRepairEarlyPaid
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤
set_option maxHeartbeats 1400000
local instance : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : MeasurableSpace (List (CompleteEdge n × Bool)) := ⊤

def earlySpend (h : ℝ) (buy : RepairTape n → CompleteEdge n → Bool) (u : RepairTape n) : ℝ :=
  stageSpend (repairUnseenGraph h u) ⊥ (repairEarlyOffers h u (buy u))

theorem earlySpend_integrable (h : ℝ) (buy : RepairTape n → CompleteEdge n → Bool)
    (hm : ∀ e, Measurable (fun u => buy u e)) :
    Integrable (earlySpend h buy) (genuineMarkedArrival (CompleteEdge n)) := by
  let keep (e : CompleteEdge n) (u : RepairTape n) := (u e).1 ≤ h
  let cheap (e : CompleteEdge n) (u : RepairTape n) := buy u e = true
  have hk (e) : MeasurableSet {u | keep e u} :=
    measurableSet_le (measurable_fst.comp (measurable_pi_apply e)) measurable_const
  have hc (e) : MeasurableSet {u | cheap e u} := (hm e) (measurableSet_singleton true)
  have hg := stageSpend_measurable_from_skeleton _ (fun _ => ⊥) (repairUnseenGraph_measurable h)
    measurable_const _ (actualRepairSkeleton_measurable keep cheap hk hc)
  have hMeas : Measurable (earlySpend h buy) := by
    simpa [earlySpend,repairEarlyOffers,actualRepairSkeleton,furnishRepairCosts,
      keep,cheap,repairPaidOffer,List.map_map,Function.comp_def] using hg
  apply actualRepairSpend_integrable _ _ _ hMeas
  intro u o ho
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ho
  exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem genuinePaidTotal_integrable_repair (K : ℕ) {M : ℝ} (hM : 0 ≤ M) (h : ℝ)
    (D : Decision n) (hD : ∀ e, Measurable (D e)) :
    Integrable (genuinePaidTotal K M D h) (genuineMarkedArrival (CompleteEdge n)) := by
  let F := genuinePaidScore K M D
  unfold genuinePaidTotal
  apply integrable_finset_sum
  intro e _
  exact Integrable.of_bound (replayJump_measurable h F (genuinePaidScore_measurable K M D hD) e).aestronglyMeasurable
    (M/n) (ae_of_all _ (fun u => replayJump_norm_le h F (M/n) (by positivity)
      (genuinePaidScore_bounds K M D hM).1 u e))

theorem actualEarly_spend_expected {η M : ℝ} (hn : 2≤n) (hη : 0<η) (hη1 : η≤1)
    (hlarge : 80*Real.log n≤η*n) (hM : 0 ≤ M) (K : ℕ)
    (D : Decision n) (hD : ∀ e, Measurable (D e)) :
    (∫ u, earlySpend (1-η) (realEarlyBuy K M D) u ∂genuineMarkedArrival (CompleteEdge n)) ≤
      (∫ u, genuinePaidTotal K M D (1-η) u ∂genuineMarkedArrival (CompleteEdge n)) +
        (n:ℝ)*(2*(n:ℝ)⁻¹^4) := by
  let μ := genuineMarkedArrival (CompleteEdge n)
  let S : Set (RepairTape n) := {u | ¬(repairUnseenGraph (1-η) u).Connected}
  have hmS : MeasurableSet S := (show MeasurableSet {G : SimpleGraph (Fin n) | ¬G.Connected}
    from MeasurableSpace.measurableSet_top).preimage (repairUnseenGraph_measurable (1-η))
  have hI : Integrable (S.indicator (fun _ : RepairTape n => (n:ℝ))) μ :=
    (integrable_const _).indicator hmS
  have hP := genuinePaidTotal_integrable_repair K hM (1-η) D hD
  have hE := earlySpend_integrable (1-η) (realEarlyBuy K M D) (realEarlyBuy_meas K M D hD)
  have hC : (∫ u, earlySpend (1-η) (realEarlyBuy K M D) u ∂μ) ≤
      ∫ u, genuinePaidTotal K M D (1-η) u + S.indicator (fun _ : RepairTape n => (n:ℝ)) u ∂μ := by
    apply integral_mono_ae hE (hP.add hI)
    filter_upwards [marked_clock_support (CompleteEdge n),actual_offer_coordinates_support n] with u ht hw
    have HH := actualEarly_repair_cost_pathwise (1-η) u (realEarlyBuy K M D u)
    rw [actualEarly_markedCost_eq K M (1-η) D u ht hw] at HH
    change earlySpend (1-η) (realEarlyBuy K M D) u ≤ genuinePaidTotal K M D (1-η) u + S.indicator (fun _ => (n:ℝ)) u
    by_cases hG : (repairUnseenGraph (1-η) u).Connected
    · rw [indicator_of_notMem (show u ∉ S from fun hh => hh hG)]
      simpa [hG,earlySpend] using HH
    · rw [indicator_of_mem (show u∈S from hG)]
      simpa [hG,earlySpend] using HH
  rw [integral_add hP hI,integral_indicator hmS,setIntegral_const,smul_eq_mul] at hC
  refine hC.trans (add_le_add_left ?_ _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (earlyUnseen_disconnect_prob hn hη hη1 hlarge) (Nat.cast_nonneg _)

#print axioms actualEarly_spend_expected

theorem early_expected_terminal_comparison [Nonempty (Fin n)] {η M : ℝ} (hη : 0<η)
    (hM : 0 ≤ M) (K : ℕ) (hK : 1 ≤ K) (D : Decision n) (hD : ∀ e, Measurable (D e)) :
    let μ := genuineMarkedArrival (CompleteEdge n)
    let B (u : RepairTape n) := actualEarlyProtectedGraph (1-η) u (realEarlyBuy K M D u)
    (∫ u,genuinePaidTotal K M D (1-η) u ∂μ) +
        cStar*(∫ u, AABRepair.residual (B u) ∂μ)/(n*η) ≤
      (∫ u,originalGenuineAuxiliaryCost K M (1-η) (cStar/η) D u ∂μ) + cStar/(η*(K+1)) := by
  let μ := genuineMarkedArrival (CompleteEdge n)
  let h := 1-η
  let B (u : RepairTape n) := actualEarlyProtectedGraph h u (realEarlyBuy K M D u)
  let R (u : RepairTape n) := AABRepair.residual (B u)
  let P := genuinePaidTotal K M D h
  let F := originalGenuineAuxiliaryCost K M h (cStar/η) D
  let a := cStar/(n*η)
  let b := cStar/(η*(K+1))
  have c0 : 0 ≤ cStar := by
    have H := choosePrice_pos (q:=(1/16:ℝ)) (by norm_num) (by norm_num)
    unfold cStar
    positivity
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => by
    let x : Fin n := Classical.choice inferInstance
    exact (Nat.not_lt_zero x.val) (h ▸ x.isLt))
  have hn' : (0:ℝ)<n := by exact_mod_cast hn0
  have ha : 0 ≤ a := by unfold a; positivity
  have hiR : Integrable R μ := residual_integrable_actual _ (actualEarlyProtectedGraph_meas _ (realEarlyBuy_meas K M D hD))
  have hiP : Integrable P μ := genuinePaidTotal_integrable_repair K hM h D hD
  have hiF : Integrable F μ := originalGenuineAuxiliaryCost_integrable K hK hM (by positivity) hn0 D hD
  have H : (∫ u,P u + a * R u ∂μ) ≤ ∫ u,F u + b ∂μ := by
    apply integral_mono_ae (hiP.add (hiR.const_mul a)) (hiF.add (integrable_const b))
    filter_upwards [actual_marked_times_distinct (E:=CompleteEdge n)] with u hu
    have hh := actualEarly_residual_le_virtual K hK M h D u hu
    change R u ≤ _ at hh
    apply (add_le_add_left (mul_le_mul_of_nonneg_left hh ha) _).trans_eq
    unfold F a b originalGenuineAuxiliaryCost
    simp only [P,Pi.add_apply]
    push_cast
    have hK' : (0:ℝ)<K+1 := by positivity
    field_simp [hη.ne',hn'.ne',hK'.ne']
    <;> ring
  rw [integral_add hiP (hiR.const_mul a),integral_const_mul,
    integral_add hiF (integrable_const b),integral_const] at H
  have hμ : μ.real univ = 1 := by simp [Measure.real]
  rw [hμ,one_smul] at H
  change _ + _ ≤ _
  calc
    _ = (∫ u,P u ∂μ) + a*(∫ u,R u ∂μ) := by unfold a; ring
    _ ≤ _ := H

#print axioms early_expected_terminal_comparison
