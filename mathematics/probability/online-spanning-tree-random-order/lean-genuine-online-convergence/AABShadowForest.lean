import AABPhysicalCount

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n : ℕ}

def edgeAddRaw (b : VirtualPartition n) (e : CompleteEdge n) :=
  physicalStep b e.val.1 e.val.2

def rawFromEdges (n : ℕ) (l : List (CompleteEdge n)) : VirtualPartition n :=
  l.foldl edgeAddRaw (initialPartition n)

def selectedGraph (n : ℕ) (l : List (CompleteEdge n)) : SimpleGraph (Fin n) :=
  l.foldl (fun p e => p ⊔ singletonEdge e.val.1 e.val.2) ⊥

theorem physicalStep_count_loss (b : VirtualPartition n) (x y : Fin n) :
    virtualComponentCount b ≤ virtualComponentCount (physicalStep b x y)+1 := by
  let a := b x
  let d := b y
  by_cases he : a=d
  · have h : physicalStep b x y = b := by
      funext v
      change mergeLabels b a d a v = b v
      rw [← he]
      by_cases hv : b v=a <;> simp [mergeLabels,hv]
    rw [h]
    omega
  · have hs : activePhysicalLabels (physicalStep b x y) = (activePhysicalLabels b).erase d := by
      ext i
      rw [Finset.mem_erase,activePhysicalLabels_iff,activePhysicalLabels_iff]
      constructor
      · rintro ⟨v,hv⟩
        change mergeLabels b a d a v = i at hv
        by_cases h : b v=a ∨ b v=d
        · have hm : mergeLabels b a d a v = a := by simp [mergeLabels,h]
          rw [hm] at hv
          exact ⟨fun hi => he (hv.trans hi), x,hv⟩
        · have hm : mergeLabels b a d a v = b v := by simp [mergeLabels,h]
          rw [hm] at hv
          exact ⟨fun hi => h (Or.inr (hv.trans hi)),v,hv⟩
      · rintro ⟨hid,v,hv⟩
        by_cases hia : i=a
        · refine ⟨x,?_⟩
          change mergeLabels b a d a x = i
          simp [mergeLabels,a,hia]
        · refine ⟨v,?_⟩
          change mergeLabels b a d a v = i
          have hva : ¬(b v=a ∨ b v=d) := by simp [hv,hia,hid]
          rw [mergeLabels,if_neg hva,hv]
    have hd : d ∈ activePhysicalLabels b := (activePhysicalLabels_iff b d).mpr ⟨y,rfl⟩
    change (activePhysicalLabels b).card ≤ (activePhysicalLabels (physicalStep b x y)).card+1
    rw [hs,Finset.card_erase_of_mem hd]
    omega

theorem selectedGraph_exactLabels (n : ℕ) (l : List (CompleteEdge n)) :
    graphLabels (selectedGraph n l) (rawFromEdges n l) := by
  have h (G : SimpleGraph (Fin n)) (b : VirtualPartition n) (hh : graphLabels G b)
      (L : List (CompleteEdge n)) :
      graphLabels (L.foldl (fun p e => p ⊔ singletonEdge e.val.1 e.val.2) G)
      (L.foldl edgeAddRaw b) := by
    induction L generalizing G b with
    | nil => exact hh
    | cons e L ih =>
      simp only [List.foldl_cons]
      exact ih _ _ (physicalStep_graphLabels hh _ _)
  exact h _ _ (graphLabels_initial n) l

theorem rawFromEdges_raw (n : ℕ) (l : List (CompleteEdge n)) : rawPhysical (rawFromEdges n l) := by
  have h (b : VirtualPartition n) (hb : rawPhysical b) (L : List (CompleteEdge n)) :
      rawPhysical (L.foldl edgeAddRaw b) := by
    induction L generalizing b with
    | nil => exact hb
    | cons e L ih => exact ih _ (physicalStep_raw _ hb _ _)
  exact h _ (fun _ => Option.some_ne_none _) l

theorem graph_subset_append (n : ℕ) (l₁ l₂ : List (CompleteEdge n)) :
    selectedGraph n (l₁++l₂) = selectedGraph n l₁ ⊔ selectedGraph n l₂ := by
  have h (G H : SimpleGraph (Fin n)) (L : List (CompleteEdge n)) :
      L.foldl (fun p e => p ⊔ singletonEdge e.val.1 e.val.2) (G ⊔ H) =
      G ⊔ L.foldl (fun p e => p ⊔ singletonEdge e.val.1 e.val.2) H := by
    induction L generalizing H with
    | nil => rfl
    | cons e L ih => simp only [List.foldl_cons,sup_assoc,ih]
  unfold selectedGraph
  rw [List.foldl_append]
  simpa only [sup_bot_eq] using h (l₁.foldl
    (fun p e => p ⊔ singletonEdge e.val.1 e.val.2) ⊥) ⊥ l₂

theorem selectedGraph_le_of_mem {n : ℕ} (l₁ l₂ : List (CompleteEdge n))
    (hsub : ∀ e ∈ l₁,e ∈ l₂) : selectedGraph n l₁ ≤ selectedGraph n l₂ := by
  have h (L : List (CompleteEdge n)) (G : SimpleGraph (Fin n)) (x y : Fin n) :
      (L.foldl (fun p e => p ⊔ singletonEdge e.val.1 e.val.2) G).Adj x y ↔
      G.Adj x y ∨ ∃ e ∈ L,(singletonEdge e.val.1 e.val.2).Adj x y := by
    induction L generalizing G with
    | nil => simp
    | cons e L ih =>
      simp only [List.foldl_cons,ih,sup_adj,List.mem_cons]
      constructor
      · rintro ((hg | he) | ⟨e',h',he'⟩)
        · exact Or.inl hg
        · exact Or.inr ⟨e,Or.inl rfl,he⟩
        · exact Or.inr ⟨e',Or.inr h',he'⟩
      · rintro (hg | ⟨e',he',hh⟩)
        · exact Or.inl (Or.inl hg)
        · rcases he' with rfl | he'
          · exact Or.inl (Or.inr hh)
          · exact Or.inr ⟨e',he',hh⟩
  intro x y hp
  cases (h l₁ ⊥ x y).mp hp with
  | inl hB => exact False.elim hB
  | inr he =>
    obtain ⟨e,he,hE⟩ := he
    exact (h l₂ ⊥ x y).mpr (Or.inr ⟨e,hsub e he,hE⟩)

theorem rawFromEdges_removal_count (n : ℕ) (cheap forgotten : List (CompleteEdge n))
    (hConnected : (selectedGraph n (cheap++forgotten)).Connected) :
    virtualComponentCount (rawFromEdges n cheap) ≤ forgotten.length+1 := by
  have hf (b : VirtualPartition n) (L : List (CompleteEdge n)) :
      virtualComponentCount b ≤ virtualComponentCount (L.foldl edgeAddRaw b)+L.length := by
    induction L generalizing b with
    | nil => simp
    | cons e L ih =>
      have hh := physicalStep_count_loss b e.val.1 e.val.2
      have ih' := ih (edgeAddRaw b e)
      change virtualComponentCount b ≤ virtualComponentCount (edgeAddRaw b e)+1 at hh
      simp only [List.foldl_cons,List.length_cons]
      omega
  have hfinal : virtualComponentCount (rawFromEdges n (cheap++forgotten)) = 1 := by
    rw [physical_label_count_components _ _ (selectedGraph_exactLabels n _)]
    letI : Subsingleton (selectedGraph n (cheap++forgotten)).ConnectedComponent :=
      ⟨fun x y => by
        induction x using Quot.ind with
        | mk x =>
          induction y using Quot.ind with
          | mk y => exact Quot.sound (hConnected.preconnected x y)⟩
    letI : Nonempty (selectedGraph n (cheap++forgotten)).ConnectedComponent :=
      hConnected.nonempty.map (selectedGraph n (cheap++forgotten)).connectedComponentMk
    exact Nat.card_unique
  have hh := hf (rawFromEdges n cheap) forgotten
  have he : forgotten.foldl edgeAddRaw (rawFromEdges n cheap) = rawFromEdges n (cheap++forgotten) := by
    simp [rawFromEdges,List.foldl_append]
  rw [he,hfinal] at hh
  omega

#print axioms rawFromEdges_removal_count
