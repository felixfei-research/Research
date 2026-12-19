import AABActualPriceDrift

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem actualVirtualReplay_eq_inclusive_ae (K : ℕ) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (μ : Measure ℝ) [NoAtoms μ] :
    (fun a => actualVirtualReplay K M D a u) =ᵐ[μ]
      (fun a => inclusiveVirtualReplay K M D a u) := by
  have h (e : CompleteEdge n) : ∀ᵐ a ∂μ, a ≠ (u e).1 := by simp [ae_iff]
  filter_upwards [Filter.eventually_all.mpr h] with a ha
  rw [actualVirtualReplay_prefix_advances]
  unfold prefixOfferEdges inclusiveVirtualReplay
  congr 1
  apply List.filter_congr
  intro e _
  have he : (u e).1 < a ↔ (u e).1 ≤ a :=
    ⟨le_of_lt, fun hn => lt_of_le_of_ne hn (ha e).symm⟩
  simp [he]

theorem virtualState_feasible (K : ℕ) (b : VirtualPartition n) (hn : 0 < n) :
    feasible (virtualState b K) := by
  refine ⟨fun k => ?_,?_⟩
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hg := exact_giant_mass (K:=K) b hn
    unfold giantMass at hg
    have hp : 0 ≤ ((giantClass b K).card : ℝ)/n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n)
    linarith

theorem virtualState_initial_exact (K : ℕ) (hn : 0 < n) :
    virtualState (initialPartition n) K = initial K := by
  funext k
  have hblock (j : Fin n) : blockMembers (initialPartition n) (some j) = {j} := by
    ext x
    simp [blockMembers,initialPartition]
  have hnblk : blockMembers (initialPartition n) none = ∅ := by
    ext x
    simp [blockMembers,initialPartition]
  have hs : (smallBlocks (initialPartition n) k).card = if k.val = 0 then n else 0 := by
    have hdesc : smallBlocks (initialPartition n) k =
      if k.val = 0 then Finset.univ.image (fun j : Fin n => some j) else ∅ := by
      ext q
      by_cases hk : k.val = 0
      · rw [if_pos hk]
        cases q <;> simp [smallBlocks,hblock,hnblk,hk]
      · rw [if_neg hk]
        cases q with
        | none => simp [smallBlocks,hnblk]
        | some j =>
          simp [smallBlocks,hblock]
          omega
    rw [hdesc]
    split <;> simp [Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold virtualState initial
  rw [hs]
  split <;> simp [hn']

theorem state_strict_integral_actual (K : ℕ) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) (k : Fin K) :
    virtualState (inclusiveVirtualReplay K M D a u) K k -
      virtualState (initialPartition n) K k -
      (∫ t in Set.Ioc 0 a, replayRateStrict (virtualCoordinateScore K M D k) u t) =
    stateNoise K M D k a u := by
  unfold stateNoise windowVolume
  rw [integral_congr_ae (replayRate_weak_ae (volume.restrict (Set.Ioc 0 a))
    (virtualCoordinateScore K M D k) u)]

theorem inclusiveVirtualReplay_valid (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) :
    validVirtual (inclusiveVirtualReplay K M D a u) K := by
  have h (L : List (CompleteEdge n)) (b : VirtualPartition n) (hb : validVirtual b K) :
      validVirtual (L.foldl (virtualAdvance K M D u) b) K := by
    induction L generalizing b with
    | nil => exact hb
    | cons e L ih =>
      rw [List.foldl_cons]
      apply ih
      unfold virtualAdvance virtualAccept
      split
      · exact validVirtual_merge b K _ _ hb (actualMergeLabels_positive b _) (actualMergeLabels_positive b _)
      · exact hb
  exact h _ _ (validVirtual_initial n K hK)

theorem inclusiveVirtualReplay_time_measurable (K : ℕ) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) :
    Measurable (fun a => inclusiveVirtualReplay K M D a u) := by
  have hl (L : List (CompleteEdge n)) (b : ℝ → VirtualPartition n) (hb : Measurable b) :
      Measurable (fun a => (L.filter (fun e => (u e).1 ≤ a)).foldl (virtualAdvance K M D u) (b a)) := by
    induction L generalizing b with
    | nil => exact hb
    | cons e L ih =>
      let c (a : ℝ) := if (u e).1 ≤ a then virtualAdvance K M D u (b a) e else b a
      have hc : Measurable c :=
        ((measurable_of_finite (fun b : VirtualPartition n => virtualAdvance K M D u b e)).comp hb).piecewise
          measurableSet_Ici hb
      have hEq (a : ℝ) : ((e::L).filter (fun e => (u e).1 ≤ a)).foldl
          (virtualAdvance K M D u) (b a) =
          (L.filter (fun e => (u e).1 ≤ a)).foldl (virtualAdvance K M D u) (c a) := by
        by_cases he : (u e).1 ≤ a <;> simp [he,c]
      simpa only [hEq] using ih c hc
  exact hl _ _ measurable_const

#print axioms inclusiveVirtualReplay_time_measurable
