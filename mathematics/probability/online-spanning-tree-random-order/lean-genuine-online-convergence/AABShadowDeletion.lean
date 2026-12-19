import AABShadowForest

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n : ℕ}

theorem pool_count_le_raw (K : ℕ) (b : VirtualPartition n) :
    virtualComponentCount (poolPhysical K b) ≤ virtualComponentCount b := by
  classical
  let f (i : Option (Fin n)) := if K < (blockMembers b i).card then none else i
  have himg : activePhysicalLabels (poolPhysical K b) = (activePhysicalLabels b).image f := by
    ext i
    rw [activePhysicalLabels_iff,Finset.mem_image]
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨b v,(activePhysicalLabels_iff b (b v)).mpr ⟨v,rfl⟩,hv⟩
    · rintro ⟨j,hj,hv⟩
      obtain ⟨v,he⟩ := (activePhysicalLabels_iff b j).mp hj
      exact ⟨v,(congrArg f he).trans hv⟩
  change (activePhysicalLabels (poolPhysical K b)).card ≤ (activePhysicalLabels b).card
  rw [himg]
  exact Finset.card_image_le

def followSelectedVirtual (K : ℕ) (b : VirtualPartition n) (e : CompleteEdge n) : VirtualPartition n :=
  virtualMerge b K (b e.val.1) (b e.val.2)

theorem selected_virtual_is_pool (K : ℕ) (hK : 1 ≤ K) (l : List (CompleteEdge n)) :
    l.foldl (followSelectedVirtual K) (initialPartition n) = poolPhysical K (rawFromEdges n l) := by
  have h (L : List (CompleteEdge n)) (b : VirtualPartition n) (hb : rawPhysical b) :
      L.foldl (followSelectedVirtual K) (poolPhysical K b) =
      poolPhysical K (L.foldl edgeAddRaw b) := by
    induction L generalizing b with
    | nil => rfl
    | cons e L ih =>
      rw [List.foldl_cons,List.foldl_cons]
      rw [show followSelectedVirtual K (poolPhysical K b) e = poolPhysical K (edgeAddRaw b e) by
        exact (poolPhysical_step_comm b hb K e.val.1 e.val.2).symm]
      exact ih _ (physicalStep_raw b hb e.val.1 e.val.2)
  unfold rawFromEdges
  rw [← h l (initialPartition n) (fun _ => Option.some_ne_none _), poolPhysical_init n K hK]

theorem actual_shadow_deletion_component_bound (K : ℕ) (hK : 1 ≤ K) (l : List (CompleteEdge n))
    (keep : CompleteEdge n → Bool) (hTree : (selectedGraph n l).Connected) :
    virtualComponentCount ((l.filter keep).foldl (followSelectedVirtual K) (initialPartition n)) ≤
      (l.filter fun e => !(keep e)).length+1 := by
  let cheap := l.filter keep
  let lost := l.filter fun e => !(keep e)
  have hsub : selectedGraph n l ≤ selectedGraph n (cheap++lost) := by
    apply selectedGraph_le_of_mem
    intro e he
    by_cases h : keep e = true
    · simp [cheap,lost,he,h]
    · have hf : keep e = false := Bool.eq_false_iff.mpr h
      simp [cheap,lost,he,hf]
  have hConnect : (selectedGraph n (cheap++lost)).Connected := hTree.mono hsub
  rw [selected_virtual_is_pool K hK]
  exact (pool_count_le_raw K _).trans (rawFromEdges_removal_count n cheap lost hConnect)

#print axioms actual_shadow_deletion_component_bound
