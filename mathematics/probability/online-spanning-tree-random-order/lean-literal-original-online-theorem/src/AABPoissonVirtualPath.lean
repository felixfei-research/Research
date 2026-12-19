import AABPoissonVirtualReplay
import AABVirtualPathScore
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1100000

def poissonCoordinateScore {n K : ℕ} (A : PoissonVirtualRule n) (i : Fin K)
    (z : CheapPhysicalOffer n) (S : Finset (CheapPhysicalOffer n)) : ℝ :=
  let b := actualPoissonVirtualReplay K A S
  virtualState (poissonVirtualStep K A S b z) K i - virtualState b K i

theorem poisson_coordinate_score_norm {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    (A : PoissonVirtualRule n) (i : Fin K) (z : CheapPhysicalOffer n)
    (S : Finset (CheapPhysicalOffer n)) : ‖poissonCoordinateScore A i z S‖≤2/(n:ℝ) := by
  unfold poissonCoordinateScore poissonVirtualStep
  dsimp only
  split
  · exact active_virtual_merge_diff_bound _ hn (actualPoissonVirtualReplay_valid K hK A S) _ _ i
  · rw [sub_self,norm_zero]
    positivity

theorem poisson_chrono_strict_of_distinct {n : ℕ} (S : Finset (CheapPhysicalOffer n))
    (hs : Set.InjOn (Prod.fst : CheapPhysicalOffer n→ℝ) (S : Set (CheapPhysicalOffer n))) :
    (poissonChronologicalOffers S).Pairwise (fun x y => x.1<y.1) := by
  have H (L : List (CheapPhysicalOffer n)) (hm : ∀ z∈L,z∈S)
      (hL : L.Pairwise poissonChronoLe) (hn : L.Nodup) : L.Pairwise (fun x y => x.1<y.1) := by
    induction L with
    | nil => simp
    | cons z L ih =>
      rw [List.pairwise_cons] at hL ⊢
      have hp := List.nodup_cons.mp hn
      refine ⟨?_,ih (fun j hj => hm j (List.mem_cons_of_mem _ hj)) hL.2 hp.2⟩
      intro y hy
      exact lt_of_le_of_ne (poisson_chrono_le_clock (hL.1 y hy))
        (fun he => hp.1 ((hs (hm z (List.mem_cons_self ..)) (hm y (List.mem_cons_of_mem _ hy)) he) ▸ hy))
  apply H
  · intro z hz
    exact (Finset.mem_sort poissonChronoLe).mp hz
  · exact Finset.sort_sorted poissonChronoLe S
  · exact Finset.sort_nodup poissonChronoLe S

theorem actual_poisson_virtual_path_telescope {n K : ℕ} (A : PoissonVirtualRule n) (i : Fin K)
    (S : Finset (CheapPhysicalOffer n))
    (hs : Set.InjOn (Prod.fst : CheapPhysicalOffer n→ℝ) (S : Set (CheapPhysicalOffer n))) :
    virtualState (actualPoissonVirtualReplay K A S) K i - virtualState (initialPartition n) K i =
      ∑ z ∈ S,poissonCoordinateScore A i z (S.filter (fun w => w.1<z.1)) := by
  let l := poissonChronologicalOffers S
  let step := poissonVirtualStep K A S
  let val (b : VirtualPartition n) := virtualState b K i
  let score (z : CheapPhysicalOffer n) := poissonCoordinateScore A i z (S.filter (fun w => w.1<z.1))
  have hstep (pre post : List (CheapPhysicalOffer n)) (z : CheapPhysicalOffer n) (he : l=pre++z::post) :
      val (step (pre.foldl step (initialPartition n)) z) -
        val (pre.foldl step (initialPartition n)) = score z := by
    have hh := poisson_chrono_strict_of_distinct S hs
    change l.Pairwise _ at hh
    rw [he] at hh
    have he' := prefixAt_split Prod.fst pre post z hh
    have hb := actualPoissonVirtualReplay_strict_prefix K A S z.1
    change actualPoissonVirtualReplay K A (S.filter (fun w => w.1<z.1)) =
      (l.filter (fun w => w.1<z.1)).foldl step (initialPartition n) at hb
    rw [he,he'] at hb
    unfold score poissonCoordinateScore
    rw [hb]
    dsimp only
    rw [poisson_virtual_step_causal K A S _ (z:=z) le_rfl]
  have htell (post pre : List (CheapPhysicalOffer n)) (he : l=pre++post) :
      val (l.foldl step (initialPartition n)) -
      val (pre.foldl step (initialPartition n)) = (post.map score).sum := by
    induction post generalizing pre with
    | nil => simp at he; rw [he]; simp
    | cons z post ih =>
      have hh : l=(pre++[z])++post := by simpa [List.append_assoc] using he
      have hv := ih (pre++[z]) hh
      have hz := hstep pre post z he
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at hv
      simp only [List.map_cons,List.sum_cons]
      linarith only [hv,hz]
  have he := htell l [] (by simp)
  have hn : l.Nodup := Finset.sort_nodup _ _
  have hsum (L : List (CheapPhysicalOffer n)) (hL : L.Nodup) :
      (L.map score).sum = ∑ z ∈ L.toFinset, score z := by
    induction L with
    | nil => simp
    | cons z L ih =>
      rw [List.map_cons,List.sum_cons,ih (List.nodup_cons.mp hL).2,List.toFinset_cons,
        Finset.sum_insert (by simpa using (List.nodup_cons.mp hL).1)]
  rw [hsum l hn] at he
  have hall : l.toFinset=S := Finset.sort_toFinset _ _
  rw [hall] at he
  exact he

#print axioms poisson_coordinate_score_norm
#print axioms actual_poisson_virtual_path_telescope
end AABFluid
