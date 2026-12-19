import AABChronologicalReplay

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1600000

variable {n K : ℕ}

def Decision (n : ℕ) :=
  (e : CompleteEdge n) → ℝ × (OfferSample (CompleteEdge n) × (VirtualPartition n × ℝ)) → Bool

def virtualOfferStep (K : ℕ) (M : ℝ) (D : Decision n) (t : ℝ)
    (u : OfferSample (CompleteEdge n)) (b : VirtualPartition n) (e : CompleteEdge n) :
    VirtualPartition n :=
  if (u e).1 < t ∧ (u e).2 ≤ M/n ∧
      D e ((u e).1,priorOffers (u e).1 u,b,(u e).2) = true then
    virtualMerge b K (b e.val.1) (b e.val.2)
  else b

def fixedVirtualReplay (K : ℕ) (M : ℝ) (D : Decision n) (L : List (CompleteEdge n)) (t : ℝ)
    (u : OfferSample (CompleteEdge n)) : VirtualPartition n :=
  L.foldl (virtualOfferStep K M D t u) (initialPartition n)

def actualVirtualReplay (K : ℕ) (M : ℝ) (D : Decision n) (t : ℝ)
    (u : OfferSample (CompleteEdge n)) : VirtualPartition n :=
  fixedVirtualReplay K M D (sortedOfferEdges u) t u

theorem virtualReplay_filter (K : ℕ) (M : ℝ) (D : Decision n) (L : List (CompleteEdge n))
    (t : ℝ) (u : OfferSample (CompleteEdge n)) (b : VirtualPartition n) :
    L.foldl (virtualOfferStep K M D t u) b =
    (L.filter fun e => (u e).1 < t).foldl (virtualOfferStep K M D t u) b := by
  induction L generalizing b with
  | nil => rfl
  | cons e L ih =>
    by_cases he : (u e).1 < t
    · simpa [he] using ih (virtualOfferStep K M D t u b e)
    · have he' : virtualOfferStep K M D t u b e = b := by simp [virtualOfferStep,he]
      simpa [he,he'] using ih b

theorem virtualOfferStep_prior_match (K : ℕ) (M : ℝ) (D : Decision n) (a : ℝ)
    (u : OfferSample (CompleteEdge n)) (b : VirtualPartition n) (e : CompleteEdge n)
    (hT : (u e).1 < a) (ha : a ≤ 1) :
    virtualOfferStep K M D a (priorOffers a u) b e = virtualOfferStep K M D a u b e := by
  have he : priorOffers a u e = u e := by simp [priorOffers,hT]
  simp only [virtualOfferStep,he,strictPrior_replay (u e).1 a hT ha]

theorem actualVirtualReplay_causal (K : ℕ) (M : ℝ) (D : Decision n)
    (a : ℝ) (ha : a ≤ 1) (u : OfferSample (CompleteEdge n)) :
    actualVirtualReplay K M D a (priorOffers a u) = actualVirtualReplay K M D a u := by
  unfold actualVirtualReplay fixedVirtualReplay
  rw [virtualReplay_filter K M D (sortedOfferEdges (priorOffers a u)) a (priorOffers a u),
    virtualReplay_filter K M D (sortedOfferEdges u) a u]
  change (prefixOfferEdges (priorOffers a u) a).foldl _ _ = (prefixOfferEdges u a).foldl _ _
  rw [prefixOfferEdges_restrict u a a le_rfl ha]
  have he (L : List (CompleteEdge n)) (b : VirtualPartition n)
      (hL : ∀ e ∈ L, (u e).1 < a) :
      L.foldl (virtualOfferStep K M D a (priorOffers a u)) b =
        L.foldl (virtualOfferStep K M D a u) b := by
    induction L generalizing b with
    | nil => rfl
    | cons e L ih =>
      rw [List.foldl_cons,List.foldl_cons,virtualOfferStep_prior_match K M D a u b e
        (hL e (List.mem_cons_self ..)) ha]
      exact ih _ (fun j hj => hL j (List.mem_cons_of_mem _ hj))
  exact he _ _ (fun e he' => (mem_prefixOfferEdges u a e).mp he')

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem virtualOfferStep_measurable (K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (e : CompleteEdge n) :
    Measurable (fun z : (ℝ × OfferSample (CompleteEdge n)) × VirtualPartition n =>
      virtualOfferStep K M D z.1.1 z.1.2 z.2 e) := by
  let Z := (ℝ × OfferSample (CompleteEdge n)) × VirtualPartition n
  have hT : Measurable (fun z : Z => (z.1.2 e).1) :=
    measurable_fst.comp ((measurable_pi_apply e).comp (measurable_snd.comp measurable_fst))
  have ht : Measurable (fun z : Z => z.1.1) := measurable_fst.comp measurable_fst
  have hw : Measurable (fun z : Z => (z.1.2 e).2) :=
    measurable_snd.comp ((measurable_pi_apply e).comp (measurable_snd.comp measurable_fst))
  have hp : Measurable (fun z : Z => priorOffers (z.1.2 e).1 z.1.2) :=
    priorOffers_joint_measurable.comp (hT.prodMk (measurable_snd.comp measurable_fst))
  have hd : Measurable (fun z : Z =>
      D e ((z.1.2 e).1,priorOffers (z.1.2 e).1 z.1.2,z.2,(z.1.2 e).2)) :=
    (hD e).comp (hT.prodMk (hp.prodMk (measurable_snd.prodMk hw)))
  have hE : MeasurableSet {z : Z | (z.1.2 e).1 < z.1.1 ∧ (z.1.2 e).2 ≤ M/n ∧
    D e ((z.1.2 e).1,priorOffers (z.1.2 e).1 z.1.2,z.2,(z.1.2 e).2) = true} :=
    (measurableSet_lt hT ht).inter ((measurableSet_le hw measurable_const).inter
      ((measurableSet_singleton true).preimage hd))
  have hG : Measurable (fun b : VirtualPartition n => virtualMerge b K (b e.val.1) (b e.val.2)) :=
    measurable_of_finite _
  exact (hG.comp measurable_snd).piecewise hE measurable_snd

theorem fixedVirtualReplay_measurable (K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (L : List (CompleteEdge n)) :
    Measurable (fun z : ℝ × OfferSample (CompleteEdge n) => fixedVirtualReplay K M D L z.1 z.2) := by
  have h : ∀ (b : ℝ × OfferSample (CompleteEdge n) → VirtualPartition n), Measurable b →
      Measurable (fun z : ℝ × OfferSample (CompleteEdge n) =>
        L.foldl (virtualOfferStep K M D z.1 z.2) (b z)) := by
    induction L with
    | nil => intro b hb; exact hb
    | cons e L ih =>
      intro b hb
      exact ih _ ((virtualOfferStep_measurable K M D hD e).comp (measurable_id.prodMk hb))
  exact h (fun _ => initialPartition n) measurable_const

theorem actualVirtualReplay_measurable (K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) :
    Measurable (fun z : ℝ × OfferSample (CompleteEdge n) => actualVirtualReplay K M D z.1 z.2) := by
  intro A hA
  let S (p : Equiv.Perm (Fin (Fintype.card (CompleteEdge n)))) : Set (ℝ × OfferSample (CompleteEdge n)) :=
    (fun z : ℝ × OfferSample (CompleteEdge n) => z.2) ⁻¹' {u | offerPermutation u = p} ∩
    (fun z => fixedVirtualReplay K M D (List.ofFn (fun i => (edgeCod (CompleteEdge n)).symm (p i)))
       z.1 z.2) ⁻¹' A
  have he : (fun z : ℝ × OfferSample (CompleteEdge n) => actualVirtualReplay K M D z.1 z.2) ⁻¹' A =
      ⋃ p, S p := by
    ext z
    simp only [S,Set.mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq,
      actualVirtualReplay,sortedOfferEdges]
    constructor
    · intro h; exact ⟨_,rfl,h⟩
    · rintro ⟨p,hp,hm⟩
      rw [hp]
      exact hm
  rw [he]
  exact MeasurableSet.iUnion fun p => ((offerOrder_chamber_measurable p).preimage measurable_snd).inter
    (fixedVirtualReplay_measurable K M D hD _ hA)

#print axioms actualVirtualReplay_measurable
#print axioms actualVirtualReplay_causal

end AABFluid
