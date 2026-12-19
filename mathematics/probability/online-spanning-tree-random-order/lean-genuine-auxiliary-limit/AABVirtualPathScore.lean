import AABActualVirtualReplay

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000

variable {n K : ℕ}

def virtualAccept (K : ℕ) (M : ℝ) (D : Decision n) (u : OfferSample (CompleteEdge n))
    (b : VirtualPartition n) (e : CompleteEdge n) (a w : ℝ) : VirtualPartition n :=
  if w ≤ M/n ∧ D e (a,priorOffers a u,b,w) = true then
    virtualMerge b K (b e.val.1) (b e.val.2)
  else b

def virtualAdvance (K : ℕ) (M : ℝ) (D : Decision n) (u : OfferSample (CompleteEdge n))
    (b : VirtualPartition n) (e : CompleteEdge n) : VirtualPartition n :=
  virtualAccept K M D u b e (u e).1 (u e).2

def inclusiveVirtualReplay (K : ℕ) (M : ℝ) (D : Decision n) (h : ℝ)
    (u : OfferSample (CompleteEdge n)) : VirtualPartition n :=
  ((sortedOfferEdges u).filter (fun e => (u e).1 ≤ h)).foldl
    (virtualAdvance K M D u) (initialPartition n)

def virtualCoordinateScore (K : ℕ) (M : ℝ) (D : Decision n) (k : Fin K) : Replay (CompleteEdge n) :=
  fun e z =>
    let b := actualVirtualReplay K M D z.1 z.2.1
    virtualState (virtualAccept K M D z.2.1 b e z.1 z.2.2) K k - virtualState b K k

theorem actualVirtualReplay_prefix_advances (K : ℕ) (M : ℝ) (D : Decision n) (a : ℝ)
    (u : OfferSample (CompleteEdge n)) :
    actualVirtualReplay K M D a u = (prefixOfferEdges u a).foldl
      (virtualAdvance K M D u) (initialPartition n) := by
  unfold actualVirtualReplay fixedVirtualReplay
  rw [virtualReplay_filter K M D (sortedOfferEdges u) a u]
  change (prefixOfferEdges u a).foldl _ _ = _
  have he (L : List (CompleteEdge n)) (b : VirtualPartition n)
      (hL : ∀ e ∈ L, (u e).1 < a) :
      L.foldl (virtualOfferStep K M D a u) b = L.foldl (virtualAdvance K M D u) b := by
    induction L generalizing b with
    | nil => rfl
    | cons e L ih =>
      have he' : (u e).1 < a := hL _ (List.mem_cons_self ..)
      have hg : virtualOfferStep K M D a u b e = virtualAdvance K M D u b e := by
        simp [virtualOfferStep,virtualAdvance,virtualAccept,he']
      rw [List.foldl_cons,List.foldl_cons,hg]
      exact ih _ (fun j hj => hL j (List.mem_cons_of_mem _ hj))
  exact he _ _ (fun e he' => (mem_prefixOfferEdges u a e).mp he')

theorem sortedOfferEdges_strict_time (u : OfferSample (CompleteEdge n))
    (hu : Function.Injective (fun e => (u e).1)) :
    (sortedOfferEdges u).Pairwise fun a b => (u a).1 < (u b).1 := by
  refine (sortedOfferEdges_order u).imp ?_
  intro a b h
  have H : (u a).1 < (u b).1 ∨ (u a).1 = (u b).1 ∧ edgeCod (CompleteEdge n) a < edgeCod (CompleteEdge n) b := by
    simpa [sortedKeyOrder,offerClockKeys,Prod.Lex.toLex_lt_toLex] using h
  rcases H with h | ⟨hh,hl⟩
  · exact h
  · have h' := hu hh
    subst b
    exact False.elim (lt_irrefl _ hl)

theorem prefixAt_split {E : Type*} (T : E → ℝ) (pre post : List E) (e : E)
    (hs : (pre ++ e::post).Pairwise (fun a b => T a < T b)) :
    (pre ++ e::post).filter (fun j => T j < T e) = pre := by
  have hf : ∀ j ∈ pre, T j < T e :=
    fun j hj => (List.pairwise_append.mp hs).2.2 _ hj _ (List.mem_cons_self ..)
  have hn : ∀ j ∈ post, ¬T j < T e :=
    fun j hj => not_lt_of_gt ((List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 _ hj)
  rw [List.filter_append,List.filter_cons,List.filter_eq_self.mpr (fun j hj => by simpa using hf j hj)]
  have hp : post.filter (fun j => T j < T e) = [] :=
    List.filter_eq_nil_iff.mpr (fun j hj => by simpa using hn j hj)
  simp [hp]

theorem priorOffers_idempotent {E : Type*} (u : OfferSample E) (t : ℝ) (ht : t ≤ 1) :
    priorOffers t (priorOffers t u) = priorOffers t u := by
  funext i
  by_cases hi : (u i).1 < t
  · simp [priorOffers,hi]
  · have hn : ¬(2:ℝ) < t := by linarith
    simp [priorOffers,hi,hn]

theorem virtual_score_uses_real_prefix (K : ℕ) (M : ℝ) (D : Decision n) (k : Fin K)
    (u : OfferSample (CompleteEdge n)) (e : CompleteEdge n)
    (pre post : List (CompleteEdge n)) (he : sortedOfferEdges u = pre ++ e::post)
    (hu : Function.Injective (fun e => (u e).1)) (h1 : (u e).1 ≤ 1) :
    virtualCoordinateScore K M D k e ((u e).1,priorOffers (u e).1 u,(u e).2) =
      virtualState (virtualAdvance K M D u (pre.foldl (virtualAdvance K M D u) (initialPartition n)) e) K k -
        virtualState (pre.foldl (virtualAdvance K M D u) (initialPartition n)) K k := by
  have hs := sortedOfferEdges_strict_time u hu
  rw [he] at hs
  have hp : prefixOfferEdges u (u e).1 = pre := by
    rw [prefixOfferEdges,he,prefixAt_split _ _ _ _ hs]
  unfold virtualCoordinateScore
  rw [actualVirtualReplay_causal _ _ _ _ h1,actualVirtualReplay_prefix_advances,hp]
  unfold virtualAdvance virtualAccept
  rw [priorOffers_idempotent u (u e).1 h1]

theorem sorted_replay_path_telescope (K : ℕ) (M : ℝ) (D : Decision n) (k : Fin K) (h : ℝ)
    (u : OfferSample (CompleteEdge n))
    (hu : Function.Injective (fun e => (u e).1)) (hu0 : ∀ e, 0 < (u e).1) (hu1 : ∀ e, (u e).1 ≤ 1) :
    virtualState (inclusiveVirtualReplay K M D h u) K k - virtualState (initialPartition n) K k =
       ∑ e,replayJump h (virtualCoordinateScore K M D k) u e := by
  let l := sortedOfferEdges u
  let act := virtualAdvance K M D u
  let step (b : VirtualPartition n) (e : CompleteEdge n) :=
    if (u e).1 ≤ h then act b e else b
  let val (b : VirtualPartition n) := virtualState b K k
  let score := replayJump h (virtualCoordinateScore K M D k) u
  have hfilter (L : List (CompleteEdge n)) (b : VirtualPartition n) :
      L.foldl step b = (L.filter fun e => (u e).1 ≤ h).foldl act b := by
    induction L generalizing b with
    | nil => rfl
    | cons e L ih =>
      by_cases he : (u e).1 ≤ h
      · simpa [he,step] using ih (act b e)
      · simpa [he,step] using ih b
  have hpre (L : List (CompleteEdge n)) (b : VirtualPartition n) (hL : ∀ e ∈ L, (u e).1 ≤ h) :
      L.foldl step b = L.foldl act b := by
    induction L generalizing b with
    | nil => rfl
    | cons e L ih =>
      have he : (u e).1 ≤ h := hL _ (List.mem_cons_self ..)
      simp only [List.foldl_cons,step,if_pos he]
      exact ih _ (fun j hj => hL j (List.mem_cons_of_mem _ hj))
  have hstep (pre post : List (CompleteEdge n)) (e : CompleteEdge n) (he : l=pre++e::post) :
      val (step (pre.foldl step (initialPartition n)) e) -
        val (pre.foldl step (initialPartition n)) = score e := by
    by_cases hh : (u e).1 ≤ h
    · have hs := sortedOfferEdges_strict_time u hu
      change l.Pairwise _ at hs
      rw [he] at hs
      have hL (j : CompleteEdge n) (hj : j∈pre) : (u j).1 ≤ h :=
        ((List.pairwise_append.mp hs).2.2 j hj e (List.mem_cons_self ..)).le.trans hh
      have he' := virtual_score_uses_real_prefix K M D k u e pre post he hu (hu1 e)
      have hm : (u e).1 ∈ Ioc 0 h := ⟨hu0 e,hh⟩
      simp only [step,if_pos hh,hpre pre _ hL,val]
      unfold score replayJump
      rw [if_pos hm,he']
    · have hnot : (u e).1 ∉ Ioc 0 h := fun h => hh h.2
      simp [step,hh,score,replayJump,hnot]
  have htell (post pre : List (CompleteEdge n)) (he : l = pre ++ post) :
      val (l.foldl step (initialPartition n)) -
      val (pre.foldl step (initialPartition n)) = (post.map score).sum := by
    induction post generalizing pre with
    | nil => simp at he; rw [he]; simp
    | cons e post ih =>
      have hh : l = (pre++[e]) ++ post := by simpa [List.append_assoc] using he
      have hv := ih (pre++[e]) hh
      have hz := hstep pre post e he
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at hv
      simp only [List.map_cons,List.sum_cons]
      linarith only [hv,hz]
  have he := htell l [] (by simp)
  have hn : l.Nodup := by
    apply (sortedOfferEdges_strict_time u hu).imp
    intro a b hab he
    subst b
    exact (lt_irrefl _) hab
  have hsum (L : List (CompleteEdge n)) (hL : L.Nodup) :
      (L.map score).sum = ∑ e ∈ L.toFinset, score e := by
    induction L with
    | nil => simp
    | cons e L ih =>
      rw [List.map_cons,List.sum_cons,ih (List.nodup_cons.mp hL).2,List.toFinset_cons,
        Finset.sum_insert (by simpa using (List.nodup_cons.mp hL).1)]
  rw [hsum l hn] at he
  have hall : l.toFinset = Finset.univ := by
    ext e
    simp [l,mem_sortedOfferEdges]
  rw [hall] at he
  simp only [List.foldl_nil,hfilter l _] at he
  exact he

#print axioms sorted_replay_path_telescope
#print axioms virtual_score_uses_real_prefix
end AABFluid
