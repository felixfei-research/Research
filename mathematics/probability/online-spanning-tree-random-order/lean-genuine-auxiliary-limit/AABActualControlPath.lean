import AABActualDriftRate
import AABExistence

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1300000
variable {n K : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local irreducible] actualVirtualReplay virtualMerge priorOffers classEdges

theorem classAcceptedWeight_pair_measurable (K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (u : OfferSample (CompleteEdge n)) (e : CompleteEdge n) :
    Measurable (fun z : ℝ × ℝ => classAcceptedWeight K M D u z.1 e z.2) := by
  have ht : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
  have hw : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
  have hpair : Measurable (fun z : ℝ × ℝ => (z.1,u)) := ht.prodMk measurable_const
  have hb := (actualVirtualReplay_measurable K M D hD).comp hpair
  have hp := priorOffers_joint_measurable.comp hpair
  have hd : Measurable (fun z : ℝ × ℝ =>
      D e (z.1,priorOffers z.1 u,actualVirtualReplay K M D z.1 u,z.2)) :=
    (hD e).comp (ht.prodMk (hp.prodMk (hb.prodMk hw)))
  exact (measurable_const : Measurable fun _ : ℝ × ℝ => (1:ℝ)).piecewise
    ((measurableSet_le hw measurable_const).inter ((measurableSet_singleton true).preimage hd))
    measurable_const

def genuineAdaptiveControl (K : ℕ) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) : Rates K :=
  fun i => classControl K M D (classEdges (actualVirtualReplay K M D a u) K i) u a

theorem genuineAdaptiveControl_isControl (K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (u : OfferSample (CompleteEdge n))
    (hn : 0 < n) (hM : 0 ≤ M) (hMn : M ≤ n) :
    isControl M (genuineAdaptiveControl K M D u) := by
  refine ⟨measurable_pi_lambda _ ?_,fun t => ⟨fun i => ?_,fun i => ?_⟩⟩
  · intro i
    let B (a : ℝ) := actualVirtualReplay K M D a u
    have hb : Measurable B := (actualVirtualReplay_measurable K M D hD).comp
      (measurable_id.prodMk measurable_const)
    let S (e : CompleteEdge n) : Set ℝ := {a | e ∈ classEdges (B a) K i ∧ a < (u e).1}
    have hS (e : CompleteEdge n) : MeasurableSet (S e) :=
      (hb (Set.toFinite {b : VirtualPartition n | e ∈ classEdges b K i}).measurableSet).inter
        measurableSet_Iio
    have hA (e : CompleteEdge n) : Measurable (fun a =>
        ∫ w,classAcceptedWeight K M D u a e w ∂unitUniform) :=
      (classAcceptedWeight_pair_measurable K M D hD u e).stronglyMeasurable.integral_prod_right'.measurable
    have hnum : Measurable (fun a : ℝ => ∑ e : CompleteEdge n,
        if a ∈ S e then ∫ w,classAcceptedWeight K M D u a e w ∂unitUniform else 0) :=
      Finset.measurable_sum _ (fun e _ => (hA e).piecewise (hS e) measurable_const)
    have hden : Measurable (fun a : ℝ => ∑ e : CompleteEdge n, if a ∈ S e then (1:ℝ) else 0) :=
      Finset.measurable_sum _ (fun e _ => measurable_const.piecewise (hS e) measurable_const)
    have hC (a : ℝ) : univ.filter (fun e => a ∈ S e) =
        classUnseen (classEdges (B a) K i) u a := by
      ext e
      simp [S,classUnseen]
    have hfun : (fun a => genuineAdaptiveControl K M D u a i) =
      (fun a => (n:ℝ) * (∑ e : CompleteEdge n,
        if a ∈ S e then ∫ w,classAcceptedWeight K M D u a e w ∂unitUniform else 0) /
        (∑ e : CompleteEdge n, if a ∈ S e then (1:ℝ) else 0)) := by
      funext a
      change (n:ℝ) * (∑ e ∈ classUnseen (classEdges (B a) K i) u a,
        ∫ w,classAcceptedWeight K M D u a e w ∂unitUniform) /
        (classUnseen (classEdges (B a) K i) u a).card = _
      rw [← Finset.sum_filter,← Finset.sum_filter,hC]
      simp
    rw [hfun]
    exact (measurable_const.mul hnum).div hden
  · exact (classControl_mem_Icc K M D hD _ u t hn hM hMn).1
  · exact (classControl_mem_Icc K M D hD _ u t hn hM hMn).2

theorem idealAdaptiveDrift_eq_dynamics (K : ℕ) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) (k : Fin K) :
    idealAdaptiveDrift K M D u a k =
      dynamics (virtualState (actualVirtualReplay K M D a u) K) (genuineAdaptiveControl K M D u a) k := by
  unfold idealAdaptiveDrift genuineAdaptiveControl dynamics drift qOf gOf
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

#print axioms genuineAdaptiveControl_isControl
#print axioms idealAdaptiveDrift_eq_dynamics
